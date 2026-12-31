module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.lift_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarMul
public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y : StackInGroupoids.{0}} {C : Scheme.{0}}
    {ρ : (schemeStack C).toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y (schemeStack C) ρ pY)
    (q : (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (s : ∀ z : Z.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) → O.obj.obj (op (n.obj z).base))
    (c : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤)),
      let y := n.obj z
      n.obj ⟨z.base, (A.m z.base r).obj z.fiber⟩ ≅
        ⟨y.base, (L.scalar y.base (s z r)).obj y.fiber⟩)
    (d : ∀ (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      let y := n.obj ((map q).obj w)
      n.obj ((map q).obj ⟨w.base, (B.m w.base r).obj w.fiber⟩) ≅
        ⟨y.base, (L.scalar y.base (s ((map q).obj w) r)).obj y.fiber⟩)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : (schemeStack C).toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
/-- On a represented chart the two identifications with a common
scalar action determine fibre comparisons with the specified images. -/
theorem chartSharedScalarLift
    (hA : normalGlobalScalarCoherence A L n s c c₀)
    (hB : normalGlobalScalarCoherence B L (map q ⋙ n) (fun w => s ((map q).obj w)) d d₀) :
    ∃ a : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      B.m T r ⋙ (q.app ⟨op T⟩).toFunctor ≅ (q.app ⟨op T⟩).toFunctor ⋙ A.m T r,
    ∀ (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)),
      n.map ((ι Z.toSchPseudofunctor w.base).map ((a w.base r).hom.app w.fiber)) ≫
        (c ((map q).obj w) r).hom = (d w r).hom := by
  let e (w : (schemeStack C).toSchPseudofunctor.CoGrothendieck) (r : Γ(w.base, ⊤)) :=
    d w r ≪≫ (c ((map q).obj w) r).symm
  have hn {x y : (schemeStack C).toSchPseudofunctor.CoGrothendieck}
      (k : x ⟶ y) (r : Γ(y.base, ⊤)) :
      (e x (k.base.appTop r)).hom ≫ n.map (normalActionScaledArrow A ((map q).map k) r) =
        n.map ((map q).map (normalActionScaledArrow B k r)) ≫ (e y r).hom := by
    obtain ⟨_, hi⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hA).2 ((map q).map k) r
    obtain ⟨_, hj⟩ := ((normalGlobalScalarCoherence_iff _ _ _ _ _ _).mp hB).2 k r
    apply (cancel_mono (c ((map q).obj y) r).hom).mp
    dsimp only [e, Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, hi, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hj.symm
  obtain ⟨a, ha, _⟩ := chartLiftScalarComparisons B A q n e hn
  refine ⟨a, fun w r => ?_⟩
  rw [ha]
  dsimp only [e, Iso.trans_hom, Iso.symm_hom] ; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
