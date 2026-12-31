module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spec_character
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

variable {X : StackInGroupoids.{u}}
  (s : ∀ x : X.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤)ˣ →* Γ(x.base, ⊤))

/-- The weight is tested on all affine objects over a chart. -/
abbrev BigJFixedChartWeight (x : X.toSchPseudofunctor.CoGrothendieck) (n : ℤ) : Prop :=
  ∀ (y : X.toSchPseudofunctor.CoGrothendieck) [IsAffine y.base] (_ : y ⟶ x)
    (u : Γ(y.base, ⊤)ˣ), s y u = ((u ^ n : Γ(y.base, ⊤)ˣ) : Γ(y.base, ⊤))

/-- A natural unit action has a weight on each connected affine chart. -/
theorem bigJFixed_chart_weight
    (hs : ∀ {x y : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) (u : Γ(x.base, ⊤)ˣ),
      f.base.appTop.hom (s x u) = s y (Units.map f.base.appTop.hom.toMonoidHom u))
    (x : X.toSchPseudofunctor.CoGrothendieck) [IsAffine x.base] [ConnectedSpace x.base] :
    ∃ n : ℤ, BigJFixedChartWeight s x n := by
  let F := X.toSchPseudofunctor
  let z (V : Scheme.{u}) (a : V ⟶ x.base) : F.CoGrothendieck :=
    ⟨V, (F.map a.op.toLoc).toFunctor.obj x.fiber⟩
  have h {V W : Scheme.{u}} (f : W ⟶ V) (a : V ⟶ x.base) (u : Γ(V, ⊤)ˣ) :
      f.appTop.hom (s (z V a) u) = s (z W (f ≫ a)) (Units.map f.appTop.hom.toMonoidHom u) := by
    let g : z W (f ≫ a) ⟶ z V a :=
      ⟨f, (F.mapComp a.op.toLoc f.op.toLoc).hom.toNatTrans.app x.fiber⟩
    exact hs g u
  obtain ⟨n, hn⟩ := bigJFixed_spec_character x.base (fun V a => s (z V a)) h
  refine ⟨n, ?_⟩
  intro y _ f u
  let g : y ⟶ z y.base f.base :=
    ⟨𝟙 _, f.fiber ≫ (F.mapId ⟨op y.base⟩).inv.toNatTrans.app _⟩
  have he := hs g u
  rw [hn y.base f.base] at he
  have hid : g.base.appTop = 𝟙 Γ(y.base, ⊤) := rfl
  rw [hid] at he
  exact he.symm

/-- Intersecting chart images force equality of weights. Use the
universal Laurent unit over a common extension of the residue fields. -/
theorem bigJFixed_chart_overlap
    {x y : X.toSchPseudofunctor.CoGrothendieck} {n m : ℤ}
    (hx : BigJFixedChartWeight s x n) (hy : BigJFixedChartWeight s y m)
    (a : x.base) (b : y.base)
    (hab : StackPoints.ofObj (X := X) x.fiber a = StackPoints.ofObj (X := X) y.fiber b) :
    n = m := by
  rw [StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk] at hab
  obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp hab
  obtain ⟨K, hK, ⟨eK⟩⟩ := (IsSpecOfField.iff L).mp hL
  have : Nontrivial K := hK.nontrivial
  let F := X.toSchPseudofunctor
  let xa : F.CoGrothendieck := ⟨_, (F.map (x.base.fromSpecResidueField a).op.toLoc).toFunctor.obj x.fiber⟩
  let yb : F.CoGrothendieck := ⟨_, (F.map (y.base.fromSpecResidueField b).op.toLoc).toFunctor.obj y.fiber⟩
  let z : F.CoGrothendieck := ⟨L, (F.map i.op.toLoc).toFunctor.obj xa.fiber⟩
  let f : z ⟶ x := (⟨i, 𝟙 _⟩ : z ⟶ xa) ≫ ⟨x.base.fromSpecResidueField a, 𝟙 _⟩
  let g : z ⟶ y := (⟨j, e.hom⟩ : z ⟶ yb) ≫ ⟨y.base.fromSpecResidueField b, 𝟙 _⟩
  let P := CommRingCat.of (LaurentPolynomial K)
  let l : Spec P ⟶ L := Spec.map (CommRingCat.ofHom LaurentPolynomial.C) ≫ eK.inv
  let w : F.CoGrothendieck := ⟨Spec P, (F.map l.op.toLoc).toFunctor.obj z.fiber⟩
  let k : w ⟶ z := ⟨l, 𝟙 _⟩
  have : IsAffine w.base := inferInstanceAs (IsAffine (Spec P))
  let t : Pˣ := LaurentPolynomial.genericUnit K
  let u := Units.map (Scheme.ΓSpecIso P).inv.hom.toMonoidHom t
  have he := (hx w (k ≫ f) u).symm.trans (hy w (k ≫ g) u)
  change ((u ^ n : Γ(Spec P, ⊤)ˣ) : Γ(Spec P, ⊤)) = ↑(u ^ m) at he
  have hinj := Units.map_injective (f := (Scheme.ΓSpecIso P).inv.hom.toMonoidHom)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso P).inv).injective
  have ht : t ^ n = t ^ m := hinj (by rw [map_zpow, map_zpow]; exact Units.ext he)
  have ht' : (LaurentPolynomial.T n : LaurentPolynomial K) = LaurentPolynomial.T m := by
    rw [← LaurentPolynomial.genericUnit_zpow_val, ← LaurentPolynomial.genericUnit_zpow_val]
    exact congrArg Units.val ht
  exact AddMonoidAlgebra.single_left_injective (R := K) one_ne_zero ht'

end HodgeAtoms
