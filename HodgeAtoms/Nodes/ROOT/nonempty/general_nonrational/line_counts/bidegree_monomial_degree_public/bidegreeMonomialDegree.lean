module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

universe u


/-- The monomial cap operator `c₁(Lx)^p ∩ c₁(Ly)^q ∩ - : CH_{p+q}(W) → CH_0(W)` for two invertible
sheaves `Lx Ly` on a scheme `W` over a field `k`: first `q` caps by `Ly`, then `p` caps by `Lx`
(Stacks 02TI). -/
noncomputable def monoCap (k : Type u) [Field k] (W : Scheme.{u}) [IsLocallyNoetherian W]
    [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] (Lx Ly : W.Modules)
    [SheafOfModules.isInvertible W Lx] [SheafOfModules.isInvertible W Ly] :
    ∀ (p q : ℕ), ChowGroup W (((p : ℤ)) + ((q : ℤ))) → ChowGroup W 0 :=
  fun p q =>
    Eq.mp (congrArg (fun t => ChowGroup W t →+ ChowGroup W 0) (zero_add ((p : ℤ))))
        (HodgeAtoms.ChernOperators.chernCapPow k Lx p 0) |>.comp
      (HodgeAtoms.ChernOperators.chernCapPow k Ly q p) |>.toFun

/-- The monomial degree of the pullback hyperplane classes on `P^a × P^b` over `ℂ`: the degree over
`ℂ` of the `p`-fold cap by the pulled-back `O(1)` of the first factor composed with the `q`-fold
cap by the pulled-back `O(1)` of the second factor, applied to the fundamental class of the
product (for `p q : ℕ` with `p + q = a + b`). -/
noncomputable def bidegreeMonomialDegree (a b : ℕ) (p q : ℕ)
    (hpq : ((p : ℤ)) + ((q : ℤ)) = (((a + b : ℕ) : ℤ))) : ℤ :=
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI : IsProper (W ↘ Spec (.of ℂ)) := private_decl% (standardProjectivePair_isProper a b)
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  let Xb : InvertibleSheaf W :=
    (InvertibleSheaf.pullback (pullback.fst _ _)).obj (standardProjectiveO1 a).2
  let Yb : InvertibleSheaf W :=
    (InvertibleSheaf.pullback (pullback.snd _ _)).obj (standardProjectiveO1 b).2
  haveI := Xb.property
  haveI := Yb.property
  let fund : ChowGroup W ((((a + b : ℕ) : ℤ))) :=
    cycleClass (Chow.closedSubschemeCycle (𝟙 W) ((((a + b : ℕ) : ℤ))))
  (Chow.properDegreeOfZeroCycles ℂ W).1
    (monoCap ℂ W Xb.obj Yb.obj p q (hpq.symm ▸ fund))

/-- Compute the monomial cap by composing the two iterated first Chern cap operators. -/
theorem monoCap_def (k : Type u) [Field k] (W : Scheme.{u}) [IsLocallyNoetherian W]
    [W.Over (Spec (.of k))]
    [LocallyOfFiniteType (W ↘ Spec (.of k))] (Lx Ly : W.Modules)
    [SheafOfModules.isInvertible W Lx] [SheafOfModules.isInvertible W Ly]
    (p q : ℕ) (β : ChowGroup W ((p : ℤ) + (q : ℤ))) :
    monoCap k W Lx Ly p q β =
      (Eq.mp (congrArg (fun t => ChowGroup W t →+ ChowGroup W 0) (zero_add ((p : ℤ))))
          (ChernOperators.chernCapPow k Lx p 0)).comp
        (ChernOperators.chernCapPow k Ly q p) β := by
  rfl

/-- Compute the monomial degree by applying the zero-cycle degree after the two cap powers,
with the fundamental class taken at the index `p + q` itself (no transport along `hpq`). -/
theorem bidegreeMonomialDegree_def (a b p q : ℕ)
    (hpq : (p : ℤ) + (q : ℤ) = ((a + b : ℕ) : ℤ)) :
    bidegreeMonomialDegree a b p q hpq =
      let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
      letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
      haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
      haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
      let Xb : InvertibleSheaf W :=
        (InvertibleSheaf.pullback (pullback.fst _ _)).obj (standardProjectiveO1 a).2
      let Yb : InvertibleSheaf W :=
        (InvertibleSheaf.pullback (pullback.snd _ _)).obj (standardProjectiveO1 b).2
      haveI := Xb.property
      haveI := Yb.property
      let fund : ChowGroup W ((p : ℤ) + (q : ℤ)) :=
        cycleClass (Chow.closedSubschemeCycle (𝟙 W) ((p : ℤ) + (q : ℤ)))
      (Chow.properDegreeOfZeroCycles ℂ W).1
        (monoCap ℂ W Xb.obj Yb.obj p q fund) := by
  have hcast {W : Scheme.{0}} [IsLocallyNoetherian W] {m n : ℤ} (e : m = n) :
      e ▸ cycleClass (Chow.closedSubschemeCycle (𝟙 W) m) =
        cycleClass (Chow.closedSubschemeCycle (𝟙 W) n) := by
    cases e
    rfl
  letI : (pullback (standardProjectiveO1 a).1.hom
      (standardProjectiveO1 b).1.hom).Over (Spec (.of ℂ)) :=
    ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  letI : IsProper ((pullback (standardProjectiveO1 a).1.hom
      (standardProjectiveO1 b).1.hom) ↘ Spec (.of ℂ)) :=
    standardProjectivePair_isProper a b
  haveI : IsLocallyNoetherian
      (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) ↘ Spec (.of ℂ))
  unfold bidegreeMonomialDegree
  dsimp only []
  congr 1
  congr 1
  exact hcast (W := pullback (standardProjectiveO1 a).1.hom
    (standardProjectiveO1 b).1.hom) hpq.symm

end HodgeAtoms
