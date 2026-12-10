import Mathlib

open Set
open scoped BigOperators

universe u v

inductive CsirmazJournalFourLabel where
  | x | y | a | b | c | d
  deriving DecidableEq

instance : Fintype CsirmazJournalFourLabel :=
  Fintype.ofList [.x, .y, .a, .b, .c, .d] (by intro label; cases label <;> simp)

abbrev CsirmazJournalFourProfile := Finset CsirmazJournalFourLabel → ℝ

abbrev CsirmazJournalFourNonempty := {s : Finset CsirmazJournalFourLabel // s.Nonempty}

def csirmazJournalFourNonemptyCoordinates (H : CsirmazJournalFourProfile) :
    CsirmazJournalFourNonempty → ℝ :=
  fun s => H s

noncomputable def csirmazJournalFourFiniteProfile {Ω : Type u} [Fintype Ω]
    {F : CsirmazJournalFourLabel → Type u} [∀ label, Fintype (F label)]
    (p : Ω → ℝ) (f : Ω → ∀ label, F label) : CsirmazJournalFourProfile := by
  classical
  exact fun s => ∑ z : ((label : s) → F label),
    Real.negMulLog (∑ ω : Ω, if s.restrict (f ω) = z then p ω else 0)

def csirmazJournalFourFiniteEntropyVectors (scale : ℝ) :
    Set (CsirmazJournalFourNonempty → ℝ) :=
  {h | ∃ (Ω : Type u) (F : CsirmazJournalFourLabel → Type u) (_ : Fintype Ω)
      (_ : ∀ label, Fintype (F label)) (p : Ω → ℝ) (f : Ω → ∀ label, F label),
      ((∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1) ∧
      h = csirmazJournalFourNonemptyCoordinates (scale • csirmazJournalFourFiniteProfile p f)}

def csirmazJournalFourAlmostEntropic (scale : ℝ) (H : CsirmazJournalFourProfile) : Prop :=
  H ∅ = 0 ∧
    csirmazJournalFourNonemptyCoordinates H ∈ closure (csirmazJournalFourFiniteEntropyVectors.{u} scale)

noncomputable def csirmazJournalFourEntropyAtom {Ω : Type v} (p : PMF Ω) (ω : Ω) : ℝ :=
  Real.negMulLog (p ω).toReal

noncomputable def csirmazJournalFourDiscreteProfile {Ω : Type v}
    {F : CsirmazJournalFourLabel → Type u} (p : PMF Ω) (f : Ω → ∀ label, F label) :
    CsirmazJournalFourProfile :=
  fun s => ∑' z, csirmazJournalFourEntropyAtom (p.map fun ω => s.restrict (f ω)) z

def csirmazJournalFourFiniteMarginalEntropy {Ω : Type v}
    {F : CsirmazJournalFourLabel → Type u} (p : PMF Ω) (f : Ω → ∀ label, F label) : Prop :=
  ∀ s : Finset CsirmazJournalFourLabel,
    Summable (csirmazJournalFourEntropyAtom (p.map fun ω => s.restrict (f ω)))

noncomputable def csirmazJournalFourCMI (H : CsirmazJournalFourProfile)
    (P Q W : Finset CsirmazJournalFourLabel) : ℝ :=
  H (P ∪ W) + H (Q ∪ W) - H W - H (P ∪ Q ∪ W)

def csirmazJournalFourRow (H : CsirmazJournalFourProfile) (k : ℕ) : Prop :=
  let X : Finset CsirmazJournalFourLabel := {.x}
  let Y : Finset CsirmazJournalFourLabel := {.y}
  let ALabel : Finset CsirmazJournalFourLabel := {.a}
  let BLabel : Finset CsirmazJournalFourLabel := {.b}
  let CLabel : Finset CsirmazJournalFourLabel := {.c}
  let DLabel : Finset CsirmazJournalFourLabel := {.d}
  let I := csirmazJournalFourCMI H
  let G := fun P Q => I X Y P + I X Y Q + I P Q ∅ - I X Y ∅
  let D := fun Z => I X Z Y + I Y Z X
  let A := D ALabel
  let B := D BLabel
  let S := G ALabel BLabel + G CLabel DLabel + B
  let q : ℝ := 2 ^ k - 1
  0 ≤ q * S + (((k : ℝ) + 1) * 2 ^ k - 1) * A + ((k : ℝ) - 1) * q * B + I X Y ALabel

-- Mathematics 14(16), 3015, Section 6, p. 11, equation (4), as transcribed in the pinned TrureTuring dossier.
-- The closure and finite-marginal-entropy PMF are the two registered formalization domains.
def wishpool_target_prop : Prop :=
  (∀ (β : ℝ), 1 < β → ∀ (H : CsirmazJournalFourProfile),
    csirmazJournalFourAlmostEntropic.{u} (Real.log β)⁻¹ H →
    ∀ (k : ℕ), 1 ≤ k → csirmazJournalFourRow H k) ∧
  (∀ (Ω : Type v) (F : CsirmazJournalFourLabel → Type u)
    (p : PMF Ω) (f : Ω → ∀ label, F label),
    csirmazJournalFourFiniteMarginalEntropy p f →
    ∀ (β : ℝ), 1 < β → ∀ (k : ℕ), 1 ≤ k →
    csirmazJournalFourRow ((Real.log β)⁻¹ • csirmazJournalFourDiscreteProfile p f) k)
