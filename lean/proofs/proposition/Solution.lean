-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Entropy.CsirmazIngleton.JournalEquationFour

open Set
open scoped BigOperators
open D5.S3.Entropy.CsirmazIngleton
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open D5.S3.Entropy.MaxEntropy (shannonEntropy)

universe u v

private def labels : Original ≃ CsirmazJournalFourLabel where
  toFun
    | .x => .x
    | .y => .y
    | .a => .a
    | .b => .b
    | .c => .c
    | .d => .d
  invFun
    | .x => .x
    | .y => .y
    | .a => .a
    | .b => .b
    | .c => .c
    | .d => .d
  left_inv l := by cases l <;> rfl
  right_inv l := by cases l <;> rfl

private abbrev localBlock (S : Finset Original) : Finset CsirmazJournalFourLabel :=
  S.map labels.toEmbedding

private def blockLabels (S : Finset Original) : S ≃ localBlock S where
  toFun l := ⟨labels l.1, Finset.mem_map.mpr ⟨l.1, l.2, rfl⟩⟩
  invFun l := ⟨labels.symm l.1, by
    obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp l.2
    change labels j = l.1 at heq
    rw [← heq, labels.symm_apply_apply]
    exact hj⟩
  left_inv l := Subtype.ext (labels.symm_apply_apply l.1)
  right_inv l := Subtype.ext (labels.apply_symm_apply l.1)

private abbrev relabelReadout {Ω : Type v} {F : CsirmazJournalFourLabel → Type u}
    (f : Ω → ∀ l, F l) (ω : Ω) (l : Original) : F (labels l) :=
  f ω (labels l)

private noncomputable def blockTuples (F : CsirmazJournalFourLabel → Type u) (S : Finset Original) :
    ((l : localBlock S) → F l.1) ≃ ((l : S) → F (labels l.1)) := by
  let e := blockLabels S
  let A : localBlock S → Type u := fun l => F l.1
  refine Equiv.ofBijective (fun z l => z (e l)) ⟨?_, ?_⟩
  · intro z z' hz
    funext l
    obtain ⟨j, rfl⟩ := e.surjective l
    exact congrFun hz j
  · intro z
    refine ⟨fun l => cast (congrArg A (e.apply_symm_apply l)) (z (e.symm l)), ?_⟩
    funext l
    have hdep (i j : S) (h : i = j) : HEq (z i) (z j) := by
      cases h
      rfl
    exact eq_of_heq ((cast_heq _ _).trans (hdep _ _ (e.symm_apply_apply l)))

private abbrev relabelProfile (H : CsirmazJournalFourProfile) : Profile Original :=
  fun S => H (localBlock S)

private theorem row_of_relabel (H : CsirmazJournalFourProfile) (k : ℕ)
    (h : journalFour (relabelProfile H) k) : csirmazJournalFourRow H k := by
  simpa [journalFour, csirmazJournalFourRow, ingleton, remainder, defect, cmi,
    csirmazJournalFourCMI, relabelProfile, localBlock, Finset.map_union, labels] using h

private theorem finiteProfile_relabel {Ω : Type u} [Fintype Ω]
    {F : CsirmazJournalFourLabel → Type u} [∀ l, Fintype (F l)]
    (p : Ω → ℝ) (f : Ω → ∀ l, F l) (S : Finset Original) :
    finiteProfile p (relabelReadout f) S =
      csirmazJournalFourFiniteProfile p f (localBlock S) := by
  classical
  let g := fun ω => (localBlock S).restrict (f ω)
  let e := blockTuples F S
  change shannonEntropy (pushforward (e ∘ g) p) =
    csirmazJournalFourFiniteProfile p f (localBlock S)
  calc
    shannonEntropy (pushforward (e ∘ g) p) =
        ∑ z : ((l : S) → F (labels l.1)), Real.negMulLog (pushforward (e ∘ g) p z) := by
      simp only [shannonEntropy, Real.negMulLog_def]
    _ = ∑ z : ((l : localBlock S) → F l.1), Real.negMulLog (pushforward (e ∘ g) p (e z)) := by
      simpa only [Function.comp_def, tsum_fintype] using
        (e.tsum_eq (fun z => Real.negMulLog (pushforward (e ∘ g) p z))).symm
    _ = csirmazJournalFourFiniteProfile p f (localBlock S) := by
      unfold csirmazJournalFourFiniteProfile
      apply Finset.sum_congr rfl
      intro z _
      apply congrArg Real.negMulLog
      unfold pushforward
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : g ω = z
      · have he : (e ∘ g) ω = e z := congrArg (fun w => e w) h
        rw [if_pos he, if_pos (show (localBlock S).restrict (f ω) = z from h)]
      · have he : (e ∘ g) ω ≠ e z := fun hx27 => h (e.injective hx27)
        rw [if_neg he, if_neg (show (localBlock S).restrict (f ω) ≠ z from h)]

private def localCoordinate (s : NonemptyCoordinate) : CsirmazJournalFourNonempty :=
  ⟨localBlock s.1, by
    obtain ⟨l, hl⟩ := s.2
    exact ⟨labels l, Finset.mem_map.mpr ⟨l, hl, rfl⟩⟩⟩

private theorem almostEntropic_relabel {scale : ℝ} {H : CsirmazJournalFourProfile}
    (hH : csirmazJournalFourAlmostEntropic.{u} scale H) :
    AlmostEntropic.{u} scale (relabelProfile H) := by
  refine ⟨?_, ?_⟩
  · simpa [relabelProfile, localBlock] using hH.1
  let L : (CsirmazJournalFourNonempty → ℝ) → NonemptyCoordinate → ℝ :=
    fun x s => x (localCoordinate s)
  have hL : Continuous L := continuous_pi fun s => continuous_apply (localCoordinate s)
  have hfinite : csirmazJournalFourFiniteEntropyVectors.{u} scale ⊆
      L ⁻¹' closure (finiteEntropyVectors.{u} scale) := by
    rintro _ ⟨Ω, F, hΩ, hF, p, f, hp, rfl⟩
    letI : Fintype Ω := hΩ
    letI : ∀ l, Fintype (F l) := hF
    apply subset_closure
    refine ⟨Ω, fun l => F (labels l), hΩ, (fun l => hF (labels l)),
      p, relabelReadout f, hp, ?_⟩
    funext s
    change scale * csirmazJournalFourFiniteProfile p f (localBlock s.1) =
      scale * finiteProfile p (relabelReadout f) s.1
    rw [finiteProfile_relabel]
  exact closure_minimal hfinite (isClosed_closure.preimage hL) hH.2

private theorem map_equiv_apply {X Y : Type*} (p : PMF X) (e : X ≃ Y) (x : X) :
    (p.map e) (e x) = p x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x]
  · simp
  · intro z hz
    exact if_neg (fun h => hz (e.injective h.symm))

private theorem marginalAtom_relabel {Ω : Type v} {F : CsirmazJournalFourLabel → Type u}
    (p : PMF Ω) (f : Ω → ∀ l, F l) (S : Finset Original)
    (z : (l : localBlock S) → F l.1) :
    entropyAtom (p.map fun ω => S.restrict (relabelReadout f ω)) (blockTuples F S z) =
      csirmazJournalFourEntropyAtom (p.map fun ω => (localBlock S).restrict (f ω)) z := by
  let e := blockTuples F S
  let g := fun ω => (localBlock S).restrict (f ω)
  change entropyAtom (p.map (e ∘ g)) (e z) = csirmazJournalFourEntropyAtom (p.map g) z
  rw [← PMF.map_comp]
  simp only [entropyAtom, realMass, csirmazJournalFourEntropyAtom, map_equiv_apply]

private theorem discreteProfile_relabel {Ω : Type v} {F : CsirmazJournalFourLabel → Type u}
    (p : PMF Ω) (f : Ω → ∀ l, F l) (S : Finset Original) :
    discreteProfile p (relabelReadout f) S =
      csirmazJournalFourDiscreteProfile p f (localBlock S) := by
  let e := blockTuples F S
  let g := entropyAtom (p.map fun ω => S.restrict (relabelReadout f ω))
  change (∑' z, g z) = ∑' z, csirmazJournalFourEntropyAtom
    (p.map fun ω => (localBlock S).restrict (f ω)) z
  rw [← e.tsum_eq g]
  exact tsum_congr (marginalAtom_relabel p f S)

theorem wishpool_solution : wishpool_target_prop := by
  constructor
  · intro β hβ H hH k hk
    exact row_of_relabel H k
      (journal_four_almostEntropic_base hβ (almostEntropic_relabel hH) k hk)
  · intro Ω F p f hp β hβ k hk
    let g := relabelReadout f
    have hp' : FiniteMarginalEntropy p g := by
      intro S
      apply (blockTuples F S).summable_iff.mp
      simpa only [Function.comp_def, g, marginalAtom_relabel] using hp (localBlock S)
    apply row_of_relabel
    have hprofile : relabelProfile ((Real.log β)⁻¹ • csirmazJournalFourDiscreteProfile p f) =
        (Real.log β)⁻¹ • discreteProfile p g := by
      funext S
      change (Real.log β)⁻¹ * csirmazJournalFourDiscreteProfile p f (localBlock S) =
        (Real.log β)⁻¹ * discreteProfile p (relabelReadout f) S
      rw [discreteProfile_relabel]
    rw [hprofile]
    exact journal_four_discrete p g hp' β hβ k hk
