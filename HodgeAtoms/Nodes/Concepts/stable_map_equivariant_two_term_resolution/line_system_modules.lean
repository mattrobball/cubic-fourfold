module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Biprod
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

variable {B : Scheme.{u}} {Y : Over B} {n : ℕ}

namespace MarkedLineSystem

/-- The direct images on the bases of a system of line bundles on the curves. -/
def directImage (L : MarkedLineSystem Y n) : MarkedModuleSystem Y n where
  obj S x := (pushforward x.of.obj.curve.toBase).obj (L.sheaf S x).obj
  map {_ _ _ y _} c := (pushforwardBaseChange c.square.toCommSq).app _ ≫
    (pushforward y.of.obj.curve.toBase).map (L.moduleMap c)
  map_id y := by
    rw [L.moduleMap_id y]
    exact directImageSquare_id (MarkedCartesianMap.id_hom y) _ _
  map_comp c₁ c₂ := by
    rw [L.moduleMap_comp c₁ c₂]
    exact directImageSquare_comp (MarkedCartesianMap.comp_hom c₁ c₂) c₁.square.toCommSq
      c₂.square.toCommSq _ _ _

/-- The modules of the direct image system are the direct images. -/
def directImageIso (L : MarkedLineSystem Y n) (S : Over B) (x : MarkedMapObject Y.hom S.hom n) :
    (pushforward x.of.obj.curve.toBase).obj (L.sheaf S x).obj ≅ L.directImage.obj S x :=
  Iso.refl _

/-- Base change in the direct image system is base change of direct images. -/
theorem directImageIso_hom_map (L : MarkedLineSystem Y n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) :
    (Scheme.Modules.pullback a.left).map (L.directImageIso T x).hom ≫ L.directImage.map c =
      ((pushforwardBaseChange c.square.toCommSq).app _ ≫
        (pushforward y.of.obj.curve.toBase).map (L.moduleMap c)) ≫ (L.directImageIso S y).hom := by
  have h : (Scheme.Modules.pullback a.left).map (L.directImageIso T x).hom = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [h]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The square of base maps, curve maps and one marking. -/
theorem markingSquare {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) (i : Fin n) :
    CommSq a.left (y.of.obj.curve.marking i) (x.of.obj.curve.marking i) c.hom :=
  ⟨(c.marking i).symm⟩

/-- The restrictions to one marking of a system of line bundles on the curves. -/
def evaluation (L : MarkedLineSystem Y n) (i : Fin n) : MarkedModuleSystem Y n where
  obj S x := (Scheme.Modules.pullback (x.of.obj.curve.marking i)).obj (L.sheaf S x).obj
  map {_ _ _ y _} c := (pullbackCompIsoOfCommSq (markingSquare c i)).hom.app _ ≫
    (Scheme.Modules.pullback (y.of.obj.curve.marking i)).map (L.moduleMap c)
  map_id y := by
    rw [L.moduleMap_id y]
    exact squarePullback_id (MarkedCartesianMap.id_hom y) _ _
  map_comp c₁ c₂ := by
    rw [L.moduleMap_comp c₁ c₂]
    exact squarePullback_comp (MarkedCartesianMap.comp_hom c₁ c₂) (markingSquare c₁ i)
      (markingSquare c₂ i) _ _ _

/-- The modules of the restriction system are the restrictions. -/
def evaluationIso (L : MarkedLineSystem Y n) (i : Fin n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) :
    (Scheme.Modules.pullback (x.of.obj.curve.marking i)).obj (L.sheaf S x).obj ≅
      (L.evaluation i).obj S x :=
  Iso.refl _

/-- Base change in the restriction system is the comparison of iterated pullbacks. -/
theorem evaluationIso_hom_map (L : MarkedLineSystem Y n) (i : Fin n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) :
    (Scheme.Modules.pullback a.left).map (L.evaluationIso i T x).hom ≫ (L.evaluation i).map c =
      ((pullbackCompIsoOfCommSq (markingSquare c i)).hom.app _ ≫
        (Scheme.Modules.pullback (y.of.obj.curve.marking i)).map (L.moduleMap c)) ≫
          (L.evaluationIso i S y).hom := by
  have h : (Scheme.Modules.pullback a.left).map (L.evaluationIso i T x).hom = 𝟙 _ :=
    CategoryTheory.Functor.map_id _ _
  rw [h]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- Base change of the restrictions to a marking is an isomorphism. -/
instance isIso_evaluation_map (L : MarkedLineSystem Y n) (i : Fin n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) : IsIso ((L.evaluation i).map c) :=
  inferInstanceAs (IsIso ((pullbackCompIsoOfCommSq (markingSquare c i)).hom.app _ ≫
    (Scheme.Modules.pullback (y.of.obj.curve.marking i)).map (L.moduleMap c)))

end MarkedLineSystem

namespace MarkedModuleSystem
variable {I : Type} [Finite I]

/-- The direct sum of a finite family of systems of modules. -/
def directSum (M : I → MarkedModuleSystem Y n) : MarkedModuleSystem Y n where
  obj S x := ⨁ fun i => (M i).obj S x
  map {_ _ a _ _} c := biproduct.lift fun i =>
    (Scheme.Modules.pullback a.left).map (biproduct.π _ i) ≫ (M i).map c
  map_id y := by
    refine biproduct.hom_ext _ _ fun i => ?_
    rw [biproduct.lift_π, (M i).map_id]
    exact (pullbackId _).hom.naturality _
  map_comp {_ _ T a₁ a₂ _ _ x} c₁ c₂ := by
    refine biproduct.hom_ext _ _ fun i => ?_
    have h := (pullbackComp a₁.left a₂.left).inv.naturality
      (biproduct.π (fun i => (M i).obj T x) i)
    rw [biproduct.lift_π, (M i).map_comp, Category.assoc, Category.assoc, biproduct.lift_π,
      ← Functor.map_comp_assoc, biproduct.lift_π, Functor.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-- The projection of a direct sum to one summand. -/
def directSumProj (M : I → MarkedModuleSystem Y n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) (i : I) : (directSum M).obj S x ⟶ (M i).obj S x :=
  biproduct.π _ i

/-- The modules of a direct sum are the direct sums of the modules. -/
def directSumIso (M : I → MarkedModuleSystem Y n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) :
    (directSum M).obj S x ≅ ⨁ fun i => (M i).obj S x :=
  Iso.refl _

/-- The identification of a direct sum respects projections. -/
theorem directSumIso_hom_π (M : I → MarkedModuleSystem Y n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) (i : I) :
    (directSumIso M S x).hom ≫ biproduct.π _ i = directSumProj M S x i :=
  Category.id_comp _

/-- Base change in a direct sum respects projections. -/
theorem directSum_map_proj (M : I → MarkedModuleSystem Y n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) (i : I) :
    (directSum M).map c ≫ directSumProj M S y i =
      (Scheme.Modules.pullback a.left).map (directSumProj M T x i) ≫ (M i).map c :=
  biproduct.lift_π _ _

/-- The map from the image of a finite direct sum under an additive functor given by isomorphisms on
the summands is an isomorphism. -/
theorem isIso_lift_map_π {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D] (F : C ⥤ D)
    [F.Additive] {X : I → C} {Z : I → D} (f : ∀ i, F.obj (X i) ⟶ Z i) [∀ i, IsIso (f i)] :
    IsIso (biproduct.lift fun i => F.map (biproduct.π X i) ≫ f i) := by
  let e := F.mapBiproduct X ≪≫ biproduct.mapIso fun i => asIso (f i)
  have he : (biproduct.lift fun i => F.map (biproduct.π X i) ≫ f i) = e.hom := by
    refine biproduct.hom_ext _ _ fun i => ?_
    simp only [e, Iso.trans_hom, biproduct.mapIso_hom, Category.assoc, biproduct.map_π,
      Functor.mapBiproduct_hom, biproduct.lift_π, asIso_hom]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f i)
      (biproduct.lift_π (f := F.obj ∘ X) (fun j => F.map (biproduct.π X j)) i))).symm
  rw [he]
  infer_instance

/-- Base change in a direct sum is an isomorphism when it is one in every summand. -/
theorem isIso_directSum_map (M : I → MarkedModuleSystem Y n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) (h : ∀ i, IsIso ((M i).map c)) :
    IsIso ((directSum M).map c) := by
  have : (Scheme.Modules.pullback a.left).Additive := inferInstance
  exact isIso_lift_map_π (Scheme.Modules.pullback a.left) (fun i => (M i).map c)

end MarkedModuleSystem
end HodgeAtoms.Stack
