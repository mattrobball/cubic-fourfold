module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarVertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
public noncomputable section
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Faithful]
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (d : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      let y := n.obj ((map q).obj w)
      n.obj ((map q).obj ⟨w.base, (B.m w.base r).obj w.fiber⟩) ≅
        ⟨y.base, (L.scalar y.base (s ((map q).obj w) r)).obj y.fiber⟩)
    (a : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      B.m T r ⋙ (q.app ⟨op T⟩).toFunctor ≅ (q.app ⟨op T⟩).toFunctor ⋙ A.m T r)
    (ha : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      n.map ((ι Z.toSchPseudofunctor w.base).map ((a w.base r).hom.app w.fiber)) ≫
        (c ((map q).obj w) r).hom = (d w r).hom)

    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀)

include ha hA hB
set_option backward.isDefEq.respectTransparency false in
theorem chartActionScalarNatural {x y : W.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y)
    (r : Γ(y.base, ⊤)) :
    (ι Z.toSchPseudofunctor x.base).map ((a x.base (k.base.appTop r)).hom.app x.fiber) ≫
        normalActionScaledArrow A ((map q).map k) r =
      (map q).map (normalActionScaledArrow B k r) ≫
        (ι Z.toSchPseudofunctor y.base).map ((a y.base r).hom.app y.fiber) := by
  obtain ⟨_, e⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hA).2 ((map q).map k) r
  obtain ⟨_, f⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hB).2 k r
  apply n.map_injective
  apply (cancel_mono (c ((map q).obj y) r).hom).mp
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e, ha y r]
  erw [← Category.assoc, ha x (k.base.appTop r)]
  exact f.symm

set_option backward.isDefEq.respectTransparency false in
theorem chartActionScalarRestrict {T T' : Scheme.{0}} (f : T' ⟶ T) (r₀ : Γ(T, ⊤))
    (x : W.toSchPseudofunctor.obj ⟨op T⟩) :
    let u := (W.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let r := (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let an := (q.naturality f.op.toLoc).hom.toNatTrans
    (a T' (f.appTop r₀)).hom.app (u.obj x) ≫
        (A.m T' (f.appTop r₀)).map (an.app x) ≫
        scalarActionPullbackAt π pX A.action f r₀ (A.restrictSection f r₀)
          ((q.app ⟨op T⟩).toFunctor.obj x) =
      (q.app ⟨op T'⟩).toFunctor.map
        (scalarActionPullbackAt ρ pY B.action f r₀ (B.restrictSection f r₀) x) ≫
        an.app ((B.m T r₀).obj x) ≫ r.map ((a T r₀).hom.app x) := by
  have e := chartActionScalarNatural A B q L n s c d a ha c₀ d₀ hA hB (cartesianLift x f) r₀
  open Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck in
    erw [ι_map_comp_eq, comp_ι_map_eq] at e
  rw [normalActionScaledArrow_apply, normalActionScaledArrow_apply] at e
  have h' := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj e).2
  intro u r an
  change (a T' (f.appTop r₀)).hom.app (u.obj x) ≫
        (A.m T' (f.appTop r₀)).map ((q.app ⟨op T'⟩).toFunctor.map (𝟙 _) ≫ an.app x) ≫
        scalarActionPullbackAt π pX A.action f r₀ (A.restrictSection f r₀)
          ((q.app ⟨op T⟩).toFunctor.obj x) =
      ((q.app ⟨op T'⟩).toFunctor.map
        ((B.m T' (f.appTop r₀)).map (𝟙 _) ≫
          scalarActionPullbackAt ρ pY B.action f r₀ (B.restrictSection f r₀) x) ≫
        an.app ((B.m T r₀).obj x)) ≫ r.map ((a T r₀).hom.app x) at h'
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc] using h'


end HodgeAtoms.Stack.CotangentLocal
