module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_morphism
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms HodgeAtoms.Stack HodgeAtoms.Cones

namespace HodgeAtoms.IntrinsicConeDescent

universe w

set_option quotPrecheck false
local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
/- The component over the test scheme `T` of an isomorphism of strong transformations, as an
isomorphism of functors on the fibres. -/
local notation "fibreIso(" e ", " T ")" => Cat.Hom.toNatIso (Iso.mk ((e).hom.as.app ⟨op T⟩)
  ((e).inv.as.app ⟨op T⟩) (congrArg (fun k => k.as.app ⟨op T⟩) (e).hom_inv_id)
  (congrArg (fun k => k.as.app ⟨op T⟩) (e).inv_hom_id))

variable {S : Scheme.{w}} {X Y C N D Q : StackInGroupoids.{w}}
  {πC : C.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {πD : D.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {πQ : Q.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
  {pU : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
  {A₀ : PointedContractingA1Action X C πC p} {B₀ : PointedContractingA1Action X N πN p}
  {t : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {Λ : D.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {Λ' : Q.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
  {cC : Λ ≫ πC ≅ πD ≫ t} {cN : Λ' ≫ πN ≅ πQ ≫ t}

/-- The unit, zero, multiplication and restriction laws of comparisons `e`, `m` along a map
`Λ : D ⟶ Z` over `t : Y ⟶ X` between stacks with actions. -/
structure BaseChangeComparisonLaws {Z : StackInGroupoids.{w}} {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {D : StackInGroupoids.{w}} {πD : D.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p) (A' : PointedContractingA1Action Y D πD pU)
    (Λ : D.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) (c : Λ ≫ q ≅ πD ≫ t)
    (e : A'.zeroSection ≫ Λ ≅ t ≫ A.zeroSection)
    (m : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A'.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A.m T s) :
    Prop where
  unit : ∀ (T : Scheme.{w}) (z : fibre(D, T)),
    atTest(Λ, T).map ((A'.unitIso T).hom.app z) ≫ (m T 1).hom.app z =
      (A.unitIso T).hom.app (atTest(Λ, T).obj z)
  zero : ∀ (T : Scheme.{w}) (z : fibre(D, T)),
    atTest(Λ, T).map ((A'.zeroIso T).hom.app z) ≫ (e.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πD, T).obj z) =
    (m T 0).hom.app z ≫ (A.zeroIso T).hom.app (atTest(Λ, T).obj z) ≫
      atTest(A.zeroSection, T).map ((c.hom.as.app ⟨op T⟩).toNatTrans.app z)
  assoc : ∀ (T : Scheme.{w}) (s r : Γ(T, ⊤)) (z : fibre(D, T)),
    (m T (s * r)).hom.app z ≫ (A.assocIso T s r).hom.app (atTest(Λ, T).obj z) =
    atTest(Λ, T).map ((A'.assocIso T s r).hom.app z) ≫
      (m T s).hom.app ((A'.m T r).obj z) ≫ (A.m T s).map ((m T r).hom.app z)
  restrict : ∀ {T T' : Scheme.{w}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(D, T)),
    (m T' (f.appTop s)).hom.app ((D.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) ≫
      (A.m T' (f.appTop s)).map ((Cat.Hom.toNatIso (Λ.naturality f.op.toLoc)).hom.app z) ≫
      scalarActionPullbackAt q p A.action f s (A.restrictSection f s) (atTest(Λ, T).obj z) =
    atTest(Λ, T').map (scalarActionPullbackAt πD pU A'.action f s (A'.restrictSection f s) z) ≫
      (Cat.Hom.toNatIso (Λ.naturality f.op.toLoc)).hom.app ((A'.m T s).obj z) ≫
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((m T s).hom.app z)

set_option backward.isDefEq.respectTransparency false in
/-- The restriction law of comparisons descends along the fibrewise faithful `Λ'`. -/
theorem baseChangeComparison_restrict (incl : EquivariantMorphism A₀ B₀)
    {A : PointedContractingA1Action Y D πD pU}
    {B : PointedContractingA1Action Y Q πQ pU}
    {eC : A.zeroSection ≫ Λ ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A Λ cC eC mC)
    {eN : B.zeroSection ≫ Λ' ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(Λ', T) ≅ atTest(Λ', T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B Λ' cN eN mN)
    (Ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (σ : Ψ ≫ Λ' ≅ Λ ≫ incl.φ)
    (act : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s)
    (hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
      atTest(Λ', T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(Λ, T).obj z))
    (hF : ∀ T : Scheme.{w}, atTest(Λ', T).Faithful) :
    ∀ {T T' : Scheme.{w}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(D, T)),
    (act T' (f.appTop s)).hom.app
        ((D.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z) ≫
      (B.m T' (f.appTop s)).map ((Ψ.naturality f.op.toLoc).hom.toNatTrans.app z) ≫
      scalarActionPullbackAt (X := Y) (Z := Q) πQ pU
        B.action f s (B.restrictSection f s) (atTest(Ψ, T).obj z) =
    atTest(Ψ, T').map (scalarActionPullbackAt (X := Y) (Z := D)
        πD pU A.action f s (A.restrictSection f s) z) ≫
      (Ψ.naturality f.op.toLoc).hom.toNatTrans.app ((A.m T s).obj z) ≫
      (Q.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((act T s).hom.app z) := by
  intro T T' f s z
  have := hF T'
  exact descend_restrict (Ψ := atTest(Ψ, T)) (Φ := atTest(Λ', T))
    (Θ := atTest(Λ ≫ incl.φ, T)) (fibreIso(σ, T))
    (Ψ' := atTest(Ψ, T')) (Φ' := atTest(Λ', T')) (Θ' := atTest(Λ ≫ incl.φ, T'))
    (mD := A.m T s) (mM := B₀.m T s) (mD' := A.m T' (f.appTop s)) (mM' := B₀.m T' (f.appTop s))
    (fibreIso(σ, T'))
    (Cat.Hom.toNatIso (Ψ.naturality f.op.toLoc))
    (Cat.Hom.toNatIso (Λ'.naturality f.op.toLoc))
    (Cat.Hom.toNatIso ((Λ ≫ incl.φ).naturality f.op.toLoc))
    (square_naturality_app Ψ Λ' (Λ ≫ incl.φ) σ f)
    (fun z => atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
        (incl.actMod T s).hom.app (atTest(Λ, T).obj z)) (mN T s) (act T s)
    (fun z => atTest(incl.φ, T').map ((mC T' (f.appTop s)).hom.app z) ≫
        (incl.actMod T' (f.appTop s)).hom.app (atTest(Λ, T').obj z)) (mN T' (f.appTop s))
    (act T' (f.appTop s)) (hkey T s) (hkey T' (f.appTop s))
    (fun z => scalarActionPullbackAt (X := Y) (Z := D)
      πD pU A.action f s (A.restrictSection f s) z)
    (fun z => scalarActionPullbackAt (X := Y) (Z := Q)
      πQ pU B.action f s (B.restrictSection f s) z)
    (fun z => scalarActionPullbackAt πN p B₀.action f s (B₀.restrictSection f s) z)
    (fun g => (scalarActionPullbackAt_naturality B₀ f s g).symm)
    (fun z => by
      have hn : ∀ z, (Cat.Hom.toNatIso ((Λ ≫ incl.φ).naturality f.op.toLoc)).hom.app z =
          atTest(incl.φ, T').map
            ((Cat.Hom.toNatIso (Λ.naturality f.op.toLoc)).hom.app z) ≫
          (Cat.Hom.toNatIso (incl.φ.naturality f.op.toLoc)).hom.app
            (atTest(Λ, T).obj z) := fun z =>
        Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
      have h := composite_restrict (Cat.Hom.toNatIso (Λ.naturality f.op.toLoc))
        (Cat.Hom.toNatIso (incl.φ.naturality f.op.toLoc)) (mC T s) (incl.actMod T s)
        (mC T' (f.appTop s)) (incl.actMod T' (f.appTop s))
        (fun z => scalarActionPullbackAt (X := Y) (Z := D)
          πD pU A.action f s (A.restrictSection f s) z)
        (fun z => scalarActionPullbackAt πC p A₀.action f s (A₀.restrictSection f s) z)
        (fun z => scalarActionPullbackAt πN p B₀.action f s (B₀.restrictSection f s) z)
        (hC.restrict f s)
        (incl.actMod_natural f s) z
      erw [hn, hn]
      exact h)
    (hN.restrict f s) z

set_option backward.isDefEq.respectTransparency false in
/-- The unit law of comparisons descends along the fibrewise faithful `Λ'`. -/
theorem baseChangeComparison_unit (incl : EquivariantMorphism A₀ B₀)
    {A : PointedContractingA1Action Y D πD pU}
    {B : PointedContractingA1Action Y Q πQ pU}
    {eC : A.zeroSection ≫ Λ ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A Λ cC eC mC)
    {eN : B.zeroSection ≫ Λ' ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(Λ', T) ≅ atTest(Λ', T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B Λ' cN eN mN)
    (Ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (σ : Ψ ≫ Λ' ≅ Λ ≫ incl.φ)
    (act : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s)
    (hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
      atTest(Λ', T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(Λ, T).obj z))
    (hF : ∀ T : Scheme.{w}, atTest(Λ', T).Faithful) :
    ∀ (T : Scheme.{w}) (z : fibre(D, T)),
    atTest(Ψ, T).map ((A.unitIso T).hom.app z) ≫ (act T 1).hom.app z =
      (B.unitIso T).hom.app (atTest(Ψ, T).obj z) := by
  intro T z
  have := hF T
  exact descend_unit (R := Γ(T, ⊤)) (Ψ := atTest(Ψ, T)) (Φ := atTest(Λ', T))
    (Θ := atTest(Λ, T) ⋙ atTest(incl.φ, T)) (fibreIso(σ, T))
    (mD := A.m T) (mQ := B.m T) (mM := B₀.m T)
    (fun s z => atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
      (incl.actMod T s).hom.app (atTest(Λ, T).obj z)) (mN T) (act T) (hkey T)
    (A.unitIso T) (B.unitIso T) (B₀.unitIso T)
    (composite_unit (Λ := atTest(Λ, T)) (φ := atTest(incl.φ, T)) (mC T 1) (incl.actMod T 1) (A.unitIso T) (A₀.unitIso T) (B₀.unitIso T)
      (hC.unit T) (incl.respectUnit T)) (hN.unit T) z

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication law of comparisons descends along the fibrewise faithful `Λ'`. -/
theorem baseChangeComparison_assoc (incl : EquivariantMorphism A₀ B₀)
    {A : PointedContractingA1Action Y D πD pU}
    {B : PointedContractingA1Action Y Q πQ pU}
    {eC : A.zeroSection ≫ Λ ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A Λ cC eC mC)
    {eN : B.zeroSection ≫ Λ' ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(Λ', T) ≅ atTest(Λ', T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B Λ' cN eN mN)
    (Ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (σ : Ψ ≫ Λ' ≅ Λ ≫ incl.φ)
    (act : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s)
    (hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
      atTest(Λ', T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(Λ, T).obj z))
    (hF : ∀ T : Scheme.{w}, atTest(Λ', T).Faithful) :
    ∀ (T : Scheme.{w}) (s r : Γ(T, ⊤)) (z : fibre(D, T)),
    (act T (s * r)).hom.app z ≫ (B.assocIso T s r).hom.app (atTest(Ψ, T).obj z) =
    atTest(Ψ, T).map ((A.assocIso T s r).hom.app z) ≫
      (act T s).hom.app ((A.m T r).obj z) ≫ (B.m T s).map ((act T r).hom.app z) := by
  intro T s r z
  have := hF T
  exact descend_assoc (R := Γ(T, ⊤)) (Ψ := atTest(Ψ, T)) (Φ := atTest(Λ', T))
    (Θ := atTest(Λ, T) ⋙ atTest(incl.φ, T)) (fibreIso(σ, T))
    (mD := A.m T) (mQ := B.m T) (mM := B₀.m T)
    (fun s z => atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
      (incl.actMod T s).hom.app (atTest(Λ, T).obj z)) (mN T) (act T) (hkey T) s r
    (A.assocIso T s r) (B.assocIso T s r) (B₀.assocIso T s r)
    (composite_assoc (Λ := atTest(Λ, T)) (φ := atTest(incl.φ, T)) (mC T s) (mC T r) (mC T (s * r)) (incl.actMod T s) (incl.actMod T r)
      (incl.actMod T (s * r)) (A.assocIso T s r) (A₀.assocIso T s r) (B₀.assocIso T s r)
      (hC.assoc T s r) (incl.respectAssoc T s r)) (hN.assoc T s r) z

set_option backward.isDefEq.respectTransparency false in
/-- The value-at-zero law of comparisons descends along the fibrewise faithful `Λ'`. -/
theorem baseChangeComparison_zero (incl : EquivariantMorphism A₀ B₀)
    {A : PointedContractingA1Action Y D πD pU}
    {B : PointedContractingA1Action Y Q πQ pU}
    {eC : A.zeroSection ≫ Λ ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A Λ cC eC mC)
    {eN : B.zeroSection ≫ Λ' ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(Λ', T) ≅ atTest(Λ', T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B Λ' cN eN mN)
    (Ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (σ : Ψ ≫ Λ' ≅ Λ ≫ incl.φ) (o : Ψ ≫ πQ ≅ πD)
    (cell : (Λ ≫ incl.φ) ≫ πN ≅ πD ≫ t)
    (hcell : ∀ (T : Scheme.{w}) z, (fibreIso(cell, T)).hom.app z =
      (fibreIso(incl.overX, T)).hom.app (atTest(Λ, T).obj z) ≫
        (fibreIso(cC, T)).hom.app z)
    (ζ : A.zeroSection ≫ Ψ ≅ B.zeroSection)
    (act : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s)
    (keyO : ∀ (T : Scheme.{w}) z,
      (fibreIso(cN, T)).hom.app (atTest(Ψ, T).obj z) ≫
        atTest(t, T).map ((fibreIso(o, T)).hom.app z) =
      atTest(πN, T).map ((fibreIso(σ, T)).hom.app z) ≫ (fibreIso(cell, T)).hom.app z)
    (keyZ : ∀ (T : Scheme.{w}) y,
      atTest(Λ', T).map ((fibreIso(ζ, T)).hom.app y) ≫ (fibreIso(eN, T)).hom.app y =
      (fibreIso(σ, T)).hom.app (atTest(A.zeroSection, T).obj y) ≫
        (Functor.isoWhiskerRight (fibreIso(eC, T)) atTest(incl.φ, T) ≪≫
          Functor.isoWhiskerLeft atTest(t, T) (fibreIso(incl.zeroMod, T))).hom.app y)
    (hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
      atTest(Λ', T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(Λ, T).obj z))
    (hF : ∀ T : Scheme.{w}, atTest(Λ', T).Faithful) :
    ∀ (T : Scheme.{w}) (z : fibre(D, T)),
    atTest(Ψ, T).map ((A.zeroIso T).hom.app z) ≫
      (ζ.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πD, T).obj z) =
    (act T 0).hom.app z ≫ (B.zeroIso T).hom.app (atTest(Ψ, T).obj z) ≫
      atTest(B.zeroSection, T).map ((o.hom.as.app ⟨op T⟩).toNatTrans.app z) := by
  intro T z
  have := hF T
  exact descend_zero (R := Γ(T, ⊤)) (Ψ := atTest(Ψ, T)) (Φ := atTest(Λ', T))
    (Θ := atTest(Λ, T) ⋙ atTest(incl.φ, T)) (fibreIso(σ, T))
    (mD := A.m T) (mQ := B.m T) (mM := B₀.m T)
    (fun s z => atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
      (incl.actMod T s).hom.app (atTest(Λ, T).obj z)) (mN T) (act T) (hkey T) (t := atTest(t, T))
    (pD := atTest(πD, T)) (pQ := atTest(πQ, T)) (pM := atTest(πN, T))
    (eD := atTest(A.zeroSection, T)) (eQ := atTest(B.zeroSection, T))
    (eM := atTest(B₀.zeroSection, T))
    (A.zeroIso T) (B.zeroIso T) (B₀.zeroIso T)
    (fibreIso(o, T)) (fibreIso(cN, T)) (fibreIso(cell, T))
    (fibreIso(ζ, T)) (fibreIso(eN, T))
    (Functor.isoWhiskerRight (fibreIso(eC, T)) atTest(incl.φ, T) ≪≫
      Functor.isoWhiskerLeft atTest(t, T) (fibreIso(incl.zeroMod, T)))
    (keyO T)
    (keyZ T)
    (composite_zero (Λ := atTest(Λ, T)) (φ := atTest(incl.φ, T)) (mC T 0) (incl.actMod T 0)
        (t := atTest(t, T))
        (pD := atTest(πD, T)) (pC := atTest(πC, T)) (pN := atTest(πN, T))
        (eD := atTest(A.zeroSection, T)) (eC := atTest(A₀.zeroSection, T))
        (eN := atTest(B₀.zeroSection, T))
        (A.zeroIso T) (A₀.zeroIso T) (B₀.zeroIso T) (fibreIso(eC, T)) (fibreIso(incl.zeroMod, T))
        (fibreIso(incl.overX, T)) (fibreIso(cC, T))
        (fibreIso(cell, T)) (hcell T) (hC.zero T) (incl.respectZero T))
    (hN.zero T) z

set_option backward.isDefEq.respectTransparency false in
/-- The laws, over an opaque map `Ψ`: they descend along the fibrewise faithful first projection. -/
theorem exists_equivariantMorphism_of_baseChange (incl : EquivariantMorphism A₀ B₀)
    {A : PointedContractingA1Action Y D πD pU}
    {B : PointedContractingA1Action Y Q πQ pU}
    {eC : A.zeroSection ≫ Λ ≅ t ≫ A₀.zeroSection}
    {mC : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      A.m T s ⋙ atTest(Λ, T) ≅ atTest(Λ, T) ⋙ A₀.m T s}
    (hC : BaseChangeComparisonLaws A₀ A Λ cC eC mC)
    {eN : B.zeroSection ≫ Λ' ≅ t ≫ B₀.zeroSection}
    {mN : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)),
      B.m T s ⋙ atTest(Λ', T) ≅ atTest(Λ', T) ⋙ B₀.m T s}
    (hN : BaseChangeComparisonLaws B₀ B Λ' cN eN mN)
    (Ψ : D.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (σ : Ψ ≫ Λ' ≅ Λ ≫ incl.φ) (o : Ψ ≫ πQ ≅ πD)
    (cell : (Λ ≫ incl.φ) ≫ πN ≅ πD ≫ t)
    (hcell : ∀ (T : Scheme.{w}) z, (fibreIso(cell, T)).hom.app z =
      (fibreIso(incl.overX, T)).hom.app (atTest(Λ, T).obj z) ≫
        (fibreIso(cC, T)).hom.app z)
    (ζ : A.zeroSection ≫ Ψ ≅ B.zeroSection)
    (act : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(Ψ, T) ≅ atTest(Ψ, T) ⋙ B.m T s)
    (keyO : ∀ (T : Scheme.{w}) z,
      (fibreIso(cN, T)).hom.app (atTest(Ψ, T).obj z) ≫
        atTest(t, T).map ((fibreIso(o, T)).hom.app z) =
      atTest(πN, T).map ((fibreIso(σ, T)).hom.app z) ≫ (fibreIso(cell, T)).hom.app z)
    (keyZ : ∀ (T : Scheme.{w}) y,
      atTest(Λ', T).map ((fibreIso(ζ, T)).hom.app y) ≫ (fibreIso(eN, T)).hom.app y =
      (fibreIso(σ, T)).hom.app (atTest(A.zeroSection, T).obj y) ≫
        (Functor.isoWhiskerRight (fibreIso(eC, T)) atTest(incl.φ, T) ≪≫
          Functor.isoWhiskerLeft atTest(t, T) (fibreIso(incl.zeroMod, T))).hom.app y)
    (hkey : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)) (z : fibre(D, T)),
      atTest(Λ', T).map ((act T s).hom.app z) ≫
          (mN T s).hom.app (atTest(Ψ, T).obj z) ≫ (B₀.m T s).map ((fibreIso(σ, T)).hom.app z) =
        (fibreIso(σ, T)).hom.app ((A.m T s).obj z) ≫
          atTest(incl.φ, T).map ((mC T s).hom.app z) ≫
          (incl.actMod T s).hom.app (atTest(Λ, T).obj z))
    (hF : ∀ T : Scheme.{w}, atTest(Λ', T).Faithful)
    (Pr : ∀ (φ : D.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor)
      (_ : φ ≫ πQ ≅ πD) (_ : A.zeroSection ≫ φ ≅ B.zeroSection)
      (_ : ∀ (T : Scheme.{w}) (s : Γ(T, ⊤)), A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s), Prop)
    (hPr : Pr Ψ o ζ act) :
    ∃ M : EquivariantMorphism A B, Pr M.φ M.overX M.zeroMod M.actMod := by
  exact ⟨{ φ := Ψ, overX := o, zeroMod := ζ, actMod := act
           actMod_natural := baseChangeComparison_restrict incl hC hN Ψ σ act hkey hF
           respectUnit := baseChangeComparison_unit incl hC hN Ψ σ act hkey hF
           respectZero := baseChangeComparison_zero incl hC hN Ψ σ o cell hcell ζ act keyO keyZ hkey hF
           respectAssoc := baseChangeComparison_assoc incl hC hN Ψ σ act hkey hF }, hPr⟩

end HodgeAtoms.IntrinsicConeDescent
