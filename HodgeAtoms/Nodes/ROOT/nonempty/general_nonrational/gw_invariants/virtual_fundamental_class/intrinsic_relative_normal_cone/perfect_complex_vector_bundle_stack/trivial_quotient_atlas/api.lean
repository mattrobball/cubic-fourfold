module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe w w₀ v u u₀

section ShrinkHoms

set_option backward.isDefEq.respectTransparency false in
/-- Action of `shrinkHomsTotalComparisonInv` on objects. -/
theorem shrinkHomsTotalComparisonInv_obj
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    (x : Pseudofunctor.CoGrothendieck Q) :
    (shrinkHomsTotalComparisonInv (Q := Q)).obj x =
      ⟨x.base, (ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).obj x.fiber⟩ := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Action of `shrinkHomsTotalComparisonInv` on morphisms, transported along the object formula. -/
theorem shrinkHomsTotalComparisonInv_map
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    {x y : Pseudofunctor.CoGrothendieck Q} (f : x ⟶ y) :
    (shrinkHomsTotalComparisonInv (Q := Q)).map f =
      eqToHom (shrinkHomsTotalComparisonInv_obj x) ≫
        (⟨f.base, (ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).map f.fiber⟩ :
          (⟨x.base, (ShrinkHoms.functor (Q.obj ⟨op x.base⟩)).obj x.fiber⟩ :
            Pseudofunctor.CoGrothendieck (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from
              Pseudofunctor.shrinkHoms Q)) ⟶
          ⟨y.base, (ShrinkHoms.functor (Q.obj ⟨op y.base⟩)).obj y.fiber⟩) ≫
        eqToHom (shrinkHomsTotalComparisonInv_obj y).symm := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- `shrinkHomsTotalComparisonInv` followed by `shrinkHomsTotalComparison` is the identity
functor. -/
theorem shrinkHomsTotalComparisonInv_comp_comparison
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    shrinkHomsTotalComparisonInv (Q := Q) ⋙ HodgeAtoms.Stack.shrinkHomsTotalComparison Q =
      𝟭 (Pseudofunctor.CoGrothendieck Q) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Functor.comp_map, Functor.id_map, shrinkHomsTotalComparisonInv,
    HodgeAtoms.Stack.shrinkHomsTotalComparison,
    HodgeAtoms.Stack.shrinkHoms_inverse_map_functor_map,
    Category.comp_id, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
/-- `shrinkHomsTotalComparison` followed by `shrinkHomsTotalComparisonInv` is the identity
functor. -/
theorem shrinkHomsTotalComparison_comp_inv
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    HodgeAtoms.Stack.shrinkHomsTotalComparison Q ⋙ shrinkHomsTotalComparisonInv (Q := Q) =
      𝟭 (Pseudofunctor.CoGrothendieck (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from
        HodgeAtoms.Stack.Pseudofunctor.shrinkHoms Q)) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [Functor.comp_map, Functor.id_map, shrinkHomsTotalComparisonInv,
    HodgeAtoms.Stack.shrinkHomsTotalComparison,
    Category.comp_id, eqToHom_refl]
  exact Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
/-- `shrinkHomsTotalComparisonInv` is an equivalence of categories. -/
instance shrinkHomsTotalComparisonInv_isEquivalence
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    (shrinkHomsTotalComparisonInv (Q := Q)).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (shrinkHomsTotalComparisonInv (Q := Q))
    (HodgeAtoms.Stack.shrinkHomsTotalComparison Q)
    (eqToIso shrinkHomsTotalComparisonInv_comp_comparison.symm)
    (eqToIso shrinkHomsTotalComparison_comp_inv)).isEquivalence_functor

set_option backward.isDefEq.respectTransparency false in
/-- `shrinkHomsTotalComparisonInv` commutes strictly with the forgetful functors to `C`. -/
theorem shrinkHomsTotalComparisonInv_forget
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)] :
    shrinkHomsTotalComparisonInv (Q := Q) ⋙
      Pseudofunctor.CoGrothendieck.forget
        (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from Pseudofunctor.shrinkHoms Q) =
      Pseudofunctor.CoGrothendieck.forget Q := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
  simp [shrinkHomsTotalComparisonInv]

set_option backward.isDefEq.respectTransparency false in
/-- `shrinkHomsTotalComparisonInv` commutes with fibre inclusions `CoGrothendieck.ι`. -/
theorem shrinkHomsTotalComparisonInv_map_ι
    {C : Type u} [Category.{v} C]
    {Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, u₀}} [∀ T, LocallySmall.{w₀} (Q.obj T)]
    (T : C) {a b : Q.obj ⟨op T⟩} (φ : a ⟶ b) :
    (shrinkHomsTotalComparisonInv (Q := Q)).map ((Pseudofunctor.CoGrothendieck.ι Q T).map φ) =
      eqToHom (shrinkHomsTotalComparisonInv_obj ⟨T, a⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι
          (show LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w₀, u₀} from Pseudofunctor.shrinkHoms Q) T).map
          ((ShrinkHoms.functor (Q.obj ⟨op T⟩)).map φ) ≫
        eqToHom (shrinkHomsTotalComparisonInv_obj ⟨T, b⟩).symm := by
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [shrinkHomsTotalComparisonInv, Pseudofunctor.CoGrothendieck.ι_map_fiber,
    Category.comp_id, eqToHom_refl, Functor.map_comp, shrinkHoms_mapId_inv_app]
  rfl

end ShrinkHoms

section TrivialAbelianQuotient

set_option backward.isDefEq.respectTransparency false in
/-- The underlying torsor of `trivialQuotientObject` is the trivial torsor. -/
theorem trivialQuotientObject_torsor
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U)))) :
    (trivialQuotientObject J A B d U b).torsor =
      Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)) := by rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the `B`-map of `trivialQuotientObject` on a group-sheaf section. -/
theorem trivialQuotientObject_toB
    {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (U : C) (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (W : Over U) (a : (A.over U).obj.obj (op W)) :
    (trivialQuotientObject J A B d U b).toB W
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) =
      ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) a +
        (B.over U).obj.map (Over.homMk W.hom (by simp)).op b := by
  dsimp only [trivialQuotientObject]
  simp only [MulEquiv.symm_apply_apply, toAdd_ofAdd]

set_option backward.isDefEq.respectTransparency false in
/-- The trivial quotient object at a restricted section is canonically isomorphic to the pullback
of the trivial quotient object at the original section. -/
def trivialQuotientObjectPullbackIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {U V : C} (g : V ⟶ U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (b' : (B.over V).obj.obj (op (Over.mk (𝟙 V))))
    (hb : b' = B.obj.map g.op b) :
    trivialQuotientObject J A B d V b' ≅
      (QuotientObject.pullbackFunctor J A B d g).obj
        (trivialQuotientObject J A B d U b) := by
  subst hb
  refine asIso { toIso := trivialTorsorPullbackIso J A g, compatible := ?_ }
  intro W p
  obtain ⟨a, rfl⟩ :=
    (abelianSheafToGrpSheafObjEquiv (A.over V) (op W)).surjective p
  dsimp only [trivialTorsorPullbackIso]
  simp only [Sheaf.Torsor.isoMk_hom_hom, Iso.refl_hom]
  change (trivialQuotientObject J A B d U b).toB ((Over.map g).obj W)
      (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) a) =
    (trivialQuotientObject J A B d V (B.obj.map g.op b)).toB W
      (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) a)
  dsimp only [trivialQuotientObject]
  have hEU : Multiplicative.toAdd
      ((abelianSheafToGrpSheafObjEquiv (A.over U)
        (op ((Over.map g).obj W))).symm
        ((abelianSheafToGrpSheafObjEquiv (A.over V) (op W)) a)) =
      Multiplicative.toAdd a := rfl
  have hEV : Multiplicative.toAdd
      ((abelianSheafToGrpSheafObjEquiv (A.over V) (op W)).symm
        ((abelianSheafToGrpSheafObjEquiv (A.over V) (op W)) a)) =
      Multiplicative.toAdd a := rfl
  rw [hEU, hEV]
  have hd : (ConcreteCategory.hom (((J.overPullback AddCommGrpCat U).map d).hom.app
      (op ((Over.map g).obj W)))) (Multiplicative.toAdd a) =
    (ConcreteCategory.hom (((J.overPullback AddCommGrpCat V).map d).hom.app (op W)))
      (Multiplicative.toAdd a) := rfl
  let W' : Over U := (Over.map g).obj W
  let φV : W ⟶ (Over.mk (𝟙 V) : Over V) := Over.homMk W.hom
  let φU : W' ⟶ (Over.mk (𝟙 U) : Over U) := Over.homMk W'.hom
  have hB : (ConcreteCategory.hom ((B.over U).obj.map φU.op)) b =
    (ConcreteCategory.hom ((B.over V).obj.map φV.op))
      ((ConcreteCategory.hom (B.obj.map g.op)) b) := by
    rw [Sheaf.over_obj_map_apply, Sheaf.over_obj_map_apply]
    have hW' : W'.hom = W.hom ≫ g := rfl
    have hφU : φU.left = W.hom ≫ g := by
      dsimp only [φU]
      exact hW'
    have hφV : φV.left = W.hom := rfl
    change (ConcreteCategory.hom (B.obj.map φU.left.op)) b =
      (ConcreteCategory.hom (B.obj.map φV.left.op))
        ((ConcreteCategory.hom (B.obj.map g.op)) b)
    rw [hφU, hφV, op_comp, Functor.map_comp]
    rfl
  exact congrArg₂ (· + ·) hd hB

set_option backward.isDefEq.respectTransparency false in
/-- Action of `trivialQuotientObjectPullbackIso` on sections of the trivial torsor. -/
theorem trivialQuotientObjectPullbackIso_hom_app
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {U V : C} (g : V ⟶ U)
    (b : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (b' : (B.over V).obj.obj (op (Over.mk (𝟙 V))))
    (hb : b' = B.obj.map g.op b) (W : Over V)
    (a : (A.over V).obj.obj (op W)) :
    (trivialQuotientObjectPullbackIso J A B d g b b' hb).hom.toIso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over V) (op W) (Multiplicative.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W))
        (Multiplicative.ofAdd a) := by
  subst hb
  change (Sheaf.Torsor.isoMk (Iso.refl _) _).hom.hom.hom.app (op W) _ = _
  rw [Sheaf.Torsor.isoMk_hom_hom]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Translation isomorphism between trivial quotient objects induced by a section `e` of `A`
with `b = d e + b'`. On the trivial torsor over `W`, it multiplies on the right by `e|_W`. -/
def trivialQuotientObjectTranslationIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    (e : A.obj.obj (op U))
    (b b' : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (hb : b = d.hom.app (op U) e + (show B.obj.obj (op U) from b')) :
    trivialQuotientObject J A B d U b ≅ trivialQuotientObject J A B d U b' := by
  let G := (abelianSheafToGrpSheaf (J.over U)).obj (A.over U)
  let E := fun W : Over U => abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
  let eW : ∀ X : (Over U)ᵒᵖ, G.obj.obj X := fun X =>
    E X.unop (Multiplicative.ofAdd (A.obj.map X.unop.hom.op e))
  have heW_nat : ∀ {X Y : (Over U)ᵒᵖ} (f : X ⟶ Y),
      G.obj.map f (eW X) = eW Y := by
    intro X Y f
    change G.obj.map (f.unop).op
        (E X.unop (Multiplicative.ofAdd (A.obj.map X.unop.hom.op e))) =
      E Y.unop (Multiplicative.ofAdd (A.obj.map Y.unop.hom.op e))
    dsimp only [G, E]
    rw [abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    congr 1
    simp only [toAdd_ofAdd]
    have hcomp : f.unop.left ≫ X.unop.hom = Y.unop.hom := Over.w f.unop
    change Multiplicative.ofAdd (((A.over U).obj.map (f.unop).op)
        (A.obj.map X.unop.hom.op e)) =
      Multiplicative.ofAdd (A.obj.map Y.unop.hom.op e)
    rw [Sheaf.over_obj_map_apply]
    change Multiplicative.ofAdd ((A.obj.map X.unop.hom.op ≫ A.obj.map f.unop.left.op) e) = _
    rw [← Functor.map_comp, ← op_comp, hcomp]
  let sheafIso : (Sheaf.Torsor.trivial G).sheaf ≅ (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun X => (Equiv.mulRight (eW X)).toIso)
      (fun {X Y} f => by
        ext p
        let pX : G.obj.obj X := show G.obj.obj X from p
        change (show G.obj.obj Y from G.obj.map f pX) * eW Y =
          (show G.obj.obj Y from G.obj.map f (pX * eW X))
        rw [map_mul, heW_nat f]))
  let torsorIso : Sheaf.Torsor.trivial G ≅ Sheaf.Torsor.trivial G :=
    Sheaf.Torsor.isoMk sheafIso (fun X g p => by
      let pX : G.obj.obj X := show G.obj.obj X from p
      let gX : G.obj.obj X := show G.obj.obj X from g
      have hL : g • p = (show (Sheaf.Torsor.trivial G).sheaf.obj.obj X from gX * pX) := by
        rw [Sheaf.Torsor.trivial_smul]
      rw [hL]
      change (show G.obj.obj X from (sheafIso.hom.hom.app X)
        (show (Sheaf.Torsor.trivial G).sheaf.obj.obj X from gX * pX)) =
        (show G.obj.obj X from gX * (show G.obj.obj X from (sheafIso.hom.hom.app X) p))
      have h1 : (show G.obj.obj X from (sheafIso.hom.hom.app X)
          (show (Sheaf.Torsor.trivial G).sheaf.obj.obj X from gX * pX)) =
          (gX * pX) * eW X := rfl
      have h2 : (show G.obj.obj X from (sheafIso.hom.hom.app X) p) = pX * eW X := rfl
      rw [h1, h2]
      exact @mul_assoc (G.obj.obj X) _ gX pX (eW X))
  refine asIso { toIso := torsorIso, compatible := ?_ }
  intro W p
  obtain ⟨a, rfl⟩ := (E W).surjective p
  have happ : torsorIso.hom.hom.hom.app (op W) (E W a) = E W a * eW (op W) := by
    dsimp only [torsorIso]
    rw [Sheaf.Torsor.isoMk_hom_hom]
    rfl
  rw [happ]
  change (trivialQuotientObject J A B d U b').toB W (E W a * eW (op W)) =
    (trivialQuotientObject J A B d U b).toB W (E W a)
  dsimp only [trivialQuotientObject, eW]
  rw [← map_mul]
  simp only [E, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_ofAdd, map_add, hb]
  have hdW : ((J.overPullback AddCommGrpCat U).map d).hom.app (op W) (A.obj.map W.hom.op e) =
      (B.over U).obj.map
        (Over.homMk W.hom (by simp) : W ⟶ (Over.mk (𝟙 U) : Over U)).op
        (show (B.over U).obj.obj (op (Over.mk (𝟙 U))) from d.hom.app (op U) e) := by
    rw [Sheaf.over_obj_map_apply]
    change d.hom.app (op W.left) (A.obj.map W.hom.op e) = B.obj.map W.hom.op (d.hom.app (op U) e)
    exact NatTrans.naturality_apply d.hom W.hom.op e
  rw [hdW, add_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Action of `trivialQuotientObjectTranslationIso` on sections of the trivial torsor. -/
theorem trivialQuotientObjectTranslationIso_hom_app
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) (U : C)
    (e : A.obj.obj (op U))
    (b b' : (B.over U).obj.obj (op (Over.mk (𝟙 U))))
    (hb : b = d.hom.app (op U) e + (show B.obj.obj (op U) from b'))
    (W : Over U) (a : (A.over U).obj.obj (op W)) :
    (trivialQuotientObjectTranslationIso J A B d U e b b' hb).hom.toIso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) *
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
          (Multiplicative.ofAdd (A.obj.map W.hom.op e)) := by
  dsimp only [trivialQuotientObjectTranslationIso]
  change (Sheaf.Torsor.isoMk _ _).hom.hom.hom.app (op W) _ = _
  rw [Sheaf.Torsor.isoMk_hom_hom]
  rfl

end TrivialAbelianQuotient

section TrivialGeometricQuotient

set_option backward.isDefEq.respectTransparency false in
/-- The canonical unit section `T ⟶ G ⊗ T` of `trivialQuotientStackObjAt G P T p` is a section of
the torsor projection and maps to `p` in `P`. -/
theorem freeModι_trivialQuotientStackObjAt {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom] (p : T ⟶ P) :
    TauCeti.freeModι G T ≫ (trivialQuotientStackObjAt G P T p).π = 𝟙 T ∧
    TauCeti.freeModι G T ≫ (trivialQuotientStackObjAt G P T p).eps = p := by
  have hι : TauCeti.freeModι G T = lift (toUnit T ≫ η[G]) (𝟙 T) := by
    rw [TauCeti.freeModι_def]
    ext <;> simp
  constructor
  · change TauCeti.freeModι G T ≫ snd G T = 𝟙 T
    rw [hι, lift_snd]
  · change TauCeti.freeModι G T ≫ (G ◁ p) ≫ γ[G, P] = p
    rw [hι, lift_whiskerLeft_assoc, Category.id_comp]
    have hcomp : lift (toUnit T ≫ η[G]) p = p ≫ lift (toUnit P ≫ η[G]) (𝟙 P) := by
      ext <;> simp
    rw [hcomp, Category.assoc, (trivialTorsor_isFppfGTorsor G P).2.2.2, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing `sectionActionHom` with the unit section recovers the given section. -/
theorem freeModι_comp_sectionActionHom {S : Scheme.{u}} {Gp P T : Over S} [GrpObj Gp]
    [ModObj Gp P] (q : QuotientStackObj Gp P T) (s : T ⟶ q.E) :
    TauCeti.freeModι Gp T ≫ sectionActionHom q s = s :=
  TauCeti.freeModι_desc Gp (quotientStackMod q) s

set_option backward.isDefEq.respectTransparency false in
/-- The action map from `G ⊗ T` determined by a section of a torsor is an isomorphism. -/
theorem sectionActionHom_isIso {S : Scheme.{u}} {Gp P T : Over S} [GrpObj Gp]
    [ModObj Gp P] [Smooth Gp.hom] (q : QuotientStackObj Gp P T)
    (s : T ⟶ q.E) (hs : s ≫ q.π = 𝟙 T) :
    IsIso (sectionActionHom q s) := by
  let : ModObj Gp T := ModObj.trivialAction Gp T
  let : ModObj Gp (Gp ⊗ T) := TauCeti.freeModObj Gp T
  let κ : Gp ⊗ T ⟶ q.E := sectionActionHom q s
  have hmod : IsModHom Gp κ := (TauCeti.freeModDesc Gp (quotientStackMod q) s).isModHom
  have hκπ : κ ≫ q.π = snd Gp T := by
    dsimp only [κ, sectionActionHom]
    rw [TauCeti.freeModDesc_hom, Category.assoc, q.isTorsor.actOver, ← Category.assoc,
      whiskerLeft_snd, Category.assoc, hs, Category.comp_id]
  have : IsFppfGTorsor (G := Gp) (snd Gp T) := (trivialTorsor_isFppfGTorsor Gp T).1
  change IsIso κ
  refine isIso_of_torsor_hom (G := Gp) (snd Gp T) q.π κ hκπ ?_
  intro W g l
  rw [Hom.smul_def, Hom.smul_def]
  have hsmul : γ[Gp, Gp ⊗ T] ≫ κ = Gp ◁ κ ≫ γ[Gp, q.E] :=
    IsModHom.smul_hom (A := Gp) (f := κ)
  rw [Category.assoc, hsmul, lift_whiskerLeft_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms out of an object of `[P / G]` over `T` equipped with a section agree as soon as
they send that section to the same map. -/
theorem quotientStackHom_ext_of_section {S : Scheme.{u}} {Gp P T : Over S}
    [GrpObj Gp] [ModObj Gp P] [Smooth Gp.hom]
    {q₁ q₂ : QuotientStackObj Gp P T}
    (s₁ : T ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 T)
    {f₁ f₂ : q₁ ⟶ q₂} (hf : s₁ ≫ f₁.u = s₁ ≫ f₂.u) :
    f₁ = f₂ := by
  let : ModObj Gp (Gp ⊗ T) := TauCeti.freeModObj Gp T
  let κ₁ : Gp ⊗ T ⟶ q₁.E := sectionActionHom q₁ s₁
  have hκ₁iso : IsIso κ₁ := sectionActionHom_isIso q₁ s₁ hs₁
  let m₁ : (TauCeti.freeMod Gp).obj T ⟶ quotientStackMod q₂ :=
    TauCeti.freeModDesc Gp (quotientStackMod q₁) s₁ ≫
      ({ hom := f₁.u } : quotientStackMod q₁ ⟶ quotientStackMod q₂)
  let m₂ : (TauCeti.freeMod Gp).obj T ⟶ quotientStackMod q₂ :=
    TauCeti.freeModDesc Gp (quotientStackMod q₁) s₁ ≫
      ({ hom := f₂.u } : quotientStackMod q₁ ⟶ quotientStackMod q₂)
  have hm : m₁ = m₂ := by
    refine TauCeti.freeMod_hom_ext (A := Gp) (X := T) (M := quotientStackMod q₂) ?_
    change TauCeti.freeModι Gp T ≫ (κ₁ ≫ f₁.u) = TauCeti.freeModι Gp T ≫ (κ₁ ≫ f₂.u)
    rw [← Category.assoc, ← Category.assoc, freeModι_comp_sectionActionHom]
    exact hf
  have hu : κ₁ ≫ f₁.u = κ₁ ≫ f₂.u := congrArg CategoryTheory.Mod.Hom.hom hm
  exact QuotientStackHom.ext ((cancel_epi κ₁).1 hu)

set_option backward.isDefEq.respectTransparency false in
/-- Two objects of `[P / G]` over `T` equipped with sections over `T` with the same image in `P`
are canonically isomorphic. -/
def quotientStackObjIsoOfSections {S : Scheme.{u}} {Gp P T : Over S}
    [GrpObj Gp] [ModObj Gp P] [Smooth Gp.hom]
    (q₁ q₂ : QuotientStackObj Gp P T)
    (s₁ : T ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 T)
    (s₂ : T ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 T)
    (heps : s₁ ≫ q₁.eps = s₂ ≫ q₂.eps) :
    q₁ ≅ q₂ := by
  letI : ModObj Gp T := ModObj.trivialAction Gp T
  letI : ModObj Gp (Gp ⊗ T) := TauCeti.freeModObj Gp T
  let κ₁ : Gp ⊗ T ⟶ q₁.E := sectionActionHom q₁ s₁
  let κ₂ : Gp ⊗ T ⟶ q₂.E := sectionActionHom q₂ s₂
  haveI hmod₁ : IsModHom Gp κ₁ := (TauCeti.freeModDesc Gp (quotientStackMod q₁) s₁).isModHom
  haveI hmod₂ : IsModHom Gp κ₂ := (TauCeti.freeModDesc Gp (quotientStackMod q₂) s₂).isModHom
  have hκ₁π : κ₁ ≫ q₁.π = snd Gp T := by
    dsimp only [κ₁, sectionActionHom]
    rw [TauCeti.freeModDesc_hom, Category.assoc, q₁.isTorsor.actOver, ← Category.assoc,
      whiskerLeft_snd, Category.assoc, hs₁, Category.comp_id]
  have hκ₂π : κ₂ ≫ q₂.π = snd Gp T := by
    dsimp only [κ₂, sectionActionHom]
    rw [TauCeti.freeModDesc_hom, Category.assoc, q₂.isTorsor.actOver, ← Category.assoc,
      whiskerLeft_snd, Category.assoc, hs₂, Category.comp_id]
  haveI hκ₁iso : IsIso κ₁ := sectionActionHom_isIso q₁ s₁ hs₁
  haveI hκ₂iso : IsIso κ₂ := sectionActionHom_isIso q₂ s₂ hs₂
  let u : q₁.E ⟶ q₂.E := (asIso κ₁).inv ≫ κ₂
  have huπ : u ≫ q₂.π = q₁.π := by
    have hcomp : (asIso κ₁).inv ≫ κ₁ = 𝟙 q₁.E := by
      simp
    calc u ≫ q₂.π
        = (asIso κ₁).inv ≫ (κ₂ ≫ q₂.π) := by simp only [u, Category.assoc]
      _ = (asIso κ₁).inv ≫ (κ₁ ≫ q₁.π) := by rw [hκ₂π, hκ₁π]
      _ = ((asIso κ₁).inv ≫ κ₁) ≫ q₁.π := (Category.assoc _ _ _).symm
      _ = q₁.π := by rw [hcomp, Category.id_comp]
  haveI hκ₁inv : IsModHom Gp (asIso κ₁).inv := by
    have : IsModHom Gp (asIso κ₁).hom := hmod₁
    infer_instance
  haveI huMod : IsModHom Gp u := by
    dsimp only [u]
    infer_instance
  have hepsκ : κ₁ ≫ q₁.eps = κ₂ ≫ q₂.eps := by
    let MP : CategoryTheory.Mod (Over S) Gp := { X := P, mod := inferInstance }
    let e₁ : CategoryTheory.Mod (Over S) Gp := quotientStackMod q₁
    let e₂ : CategoryTheory.Mod (Over S) Gp := quotientStackMod q₂
    let f₁ : (TauCeti.freeMod Gp).obj T ⟶ MP :=
      TauCeti.freeModDesc Gp e₁ s₁ ≫ ({ hom := q₁.eps } : e₁ ⟶ MP)
    let f₂ : (TauCeti.freeMod Gp).obj T ⟶ MP :=
      TauCeti.freeModDesc Gp e₂ s₂ ≫ ({ hom := q₂.eps } : e₂ ⟶ MP)
    have hf : f₁ = f₂ := by
      refine TauCeti.freeMod_hom_ext (A := Gp) (X := T) (M := MP) (f := f₁) (g := f₂) ?_
      dsimp only [f₁, f₂]
      rw [CategoryTheory.Mod.comp_hom', CategoryTheory.Mod.comp_hom']
      change TauCeti.freeModι Gp T ≫ (TauCeti.freeModDesc Gp e₁ s₁).hom ≫ q₁.eps =
        TauCeti.freeModι Gp T ≫ (TauCeti.freeModDesc Gp e₂ s₂).hom ≫ q₂.eps
      rw [← Category.assoc, ← Category.assoc,
        TauCeti.freeModι_desc Gp e₁ s₁, TauCeti.freeModι_desc Gp e₂ s₂]
      exact heps
    exact congrArg CategoryTheory.Mod.Hom.hom hf
  have hepsu : u ≫ q₂.eps = q₁.eps := by
    have h : (asIso κ₁).hom ≫ (u ≫ q₂.eps) = (asIso κ₁).hom ≫ q₁.eps := by
      calc (asIso κ₁).hom ≫ (u ≫ q₂.eps)
          = ((asIso κ₁).hom ≫ (asIso κ₁).inv) ≫ (κ₂ ≫ q₂.eps) := by
              simp only [u, Category.assoc]
        _ = 𝟙 _ ≫ (κ₂ ≫ q₂.eps) := by rw [Iso.hom_inv_id]
        _ = κ₂ ≫ q₂.eps := Category.id_comp _
        _ = κ₁ ≫ q₁.eps := hepsκ.symm
        _ = (asIso κ₁).hom ≫ q₁.eps := rfl
    exact (cancel_epi (asIso κ₁).hom).1 h
  exact asIso (X := q₁) (Y := q₂)
    { u := u
      overT := huπ
      isIso := inferInstance
      equivariant := inferInstance
      commutes := hepsu }

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism of `quotientStackObjIsoOfSections` sends the first section to the second. -/
theorem quotientStackObjIsoOfSections_hom_u_section {S : Scheme.{u}} {Gp P T : Over S}
    [GrpObj Gp] [ModObj Gp P] [Smooth Gp.hom]
    (q₁ q₂ : QuotientStackObj Gp P T)
    (s₁ : T ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 T)
    (s₂ : T ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 T)
    (heps : s₁ ≫ q₁.eps = s₂ ≫ q₂.eps) :
    s₁ ≫ (quotientStackObjIsoOfSections q₁ q₂ s₁ hs₁ s₂ hs₂ heps).hom.u = s₂ := by
  let : ModObj Gp T := ModObj.trivialAction Gp T
  let : ModObj Gp (Gp ⊗ T) := TauCeti.freeModObj Gp T
  let κ₁ : Gp ⊗ T ⟶ q₁.E := sectionActionHom q₁ s₁
  let κ₂ : Gp ⊗ T ⟶ q₂.E := sectionActionHom q₂ s₂
  have hκ₁iso : IsIso κ₁ := sectionActionHom_isIso q₁ s₁ hs₁
  change s₁ ≫ ((asIso κ₁).inv ≫ κ₂) = s₂
  calc s₁ ≫ ((asIso κ₁).inv ≫ κ₂)
      = (TauCeti.freeModι Gp T ≫ κ₁) ≫ ((asIso κ₁).inv ≫ κ₂) := by
          rw [freeModι_comp_sectionActionHom]
    _ = TauCeti.freeModι Gp T ≫ (κ₁ ≫ (asIso κ₁).inv) ≫ κ₂ := by
          simp only [Category.assoc]
    _ = TauCeti.freeModι Gp T ≫ κ₂ := by
          rw [show κ₁ ≫ (asIso κ₁).inv = 𝟙 (Gp ⊗ T) from Iso.hom_inv_id (asIso κ₁),
            Category.id_comp]
    _ = s₂ := freeModι_comp_sectionActionHom q₂ s₂

set_option backward.isDefEq.respectTransparency false in
/-- The trivial-torsor object at `p' = g ≫ p` is canonically isomorphic to the base change along
`g` of the trivial-torsor object at `p`. -/
def trivialQuotientStackObjAtPullbackIso {S : Scheme.{u}} (G P : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T' T : Over S} (g : T' ⟶ T)
    (p : T ⟶ P) (p' : T' ⟶ P) (hp : p' = g ≫ p) :
    trivialQuotientStackObjAt G P T' p' ≅
      QuotientStack.pullbackObj g (trivialQuotientStackObjAt G P T p) :=
  let q₁ := trivialQuotientStackObjAt G P T' p'
  let q₀ := trivialQuotientStackObjAt G P T p
  let s₁ : T' ⟶ q₁.E := TauCeti.freeModι G T'
  let hcompat : (g ≫ TauCeti.freeModι G T) ≫ q₀.π = 𝟙 T' ≫ g := by
    dsimp only [q₀]
    rw [Category.assoc, (freeModι_trivialQuotientStackObjAt G P T p).1,
      Category.comp_id, Category.id_comp]
  let s₂ : T' ⟶ (QuotientStack.pullbackObj g q₀).E := pullback.lift (g ≫ TauCeti.freeModι G T) (𝟙 T') hcompat
  quotientStackObjIsoOfSections q₁ (QuotientStack.pullbackObj g q₀)
    s₁ (freeModι_trivialQuotientStackObjAt G P T' p').1
    s₂ (pullback.lift_snd _ _ _)
    (by
      rw [(freeModι_trivialQuotientStackObjAt G P T' p').2, hp]
      change g ≫ p = (pullback.lift (g ≫ TauCeti.freeModι G T) (𝟙 T') hcompat) ≫
        (pullback.fst (trivialQuotientStackObjAt G P T p).π g ≫
          (trivialQuotientStackObjAt G P T p).eps)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc,
        (freeModι_trivialQuotientStackObjAt G P T p).2])

set_option backward.isDefEq.respectTransparency false in
/-- The pullback isomorphism of `trivialQuotientStackObjAt` sends the unit section over `T'` to
the pullback of the unit section over `T` on the first projection. -/
theorem trivialQuotientStackObjAtPullbackIso_hom_u_fst {S : Scheme.{u}} (G P : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom] {T' T : Over S} (g : T' ⟶ T)
    (p : T ⟶ P) (p' : T' ⟶ P) (hp : p' = g ≫ p) :
    TauCeti.freeModι G T' ≫
      (trivialQuotientStackObjAtPullbackIso G P g p p' hp).hom.u ≫
        pullback.fst (trivialQuotientStackObjAt G P T p).π g =
      g ≫ TauCeti.freeModι G T := by
  rw [← Category.assoc]
  have h : TauCeti.freeModι G T' ≫
      (trivialQuotientStackObjAtPullbackIso G P g p p' hp).hom.u =
      pullback.lift (g ≫ TauCeti.freeModι G T) (𝟙 T') (by
        rw [Category.assoc, (freeModι_trivialQuotientStackObjAt G P T p).1,
          Category.comp_id, Category.id_comp]) := by
    unfold trivialQuotientStackObjAtPullbackIso
    exact quotientStackObjIsoOfSections_hom_u_section _ _ _ _ _ _ _
  rw [h, pullback.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The trivial-torsor object at `p : T ⟶ P` is canonically isomorphic to the pullback along `p`
of the universal trivial-torsor object over `P`. -/
def trivialQuotientStackObjAtIsoPullback {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom] (p : T ⟶ P) :
    trivialQuotientStackObjAt G P T p ≅
      QuotientStack.pullbackObj p (trivialQuotientStackObj G P) :=
  let q₁ := trivialQuotientStackObjAt G P T p
  let qP := trivialQuotientStackObj G P
  let sP : P ⟶ qP.E := lift (toUnit P ≫ η[G]) (𝟙 P)
  let hcompat : (p ≫ sP) ≫ qP.π = 𝟙 T ≫ p := by
    dsimp only [sP, qP, trivialQuotientStackObj]
    rw [Category.assoc, (trivialTorsor_isFppfGTorsor G P).2.2.1, Category.comp_id, Category.id_comp]
  let s₂ : T ⟶ (QuotientStack.pullbackObj p qP).E := pullback.lift (p ≫ sP) (𝟙 T) hcompat
  quotientStackObjIsoOfSections q₁ (QuotientStack.pullbackObj p qP)
    (TauCeti.freeModι G T) (freeModι_trivialQuotientStackObjAt G P T p).1
    s₂ (pullback.lift_snd _ _ _)
    (by
      rw [(freeModι_trivialQuotientStackObjAt G P T p).2]
      change p = (pullback.lift (p ≫ lift (toUnit P ≫ η[G]) (𝟙 P)) (𝟙 T) hcompat) ≫
        (pullback.fst (trivialQuotientStackObj G P).π p ≫
          (trivialQuotientStackObj G P).eps)
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      dsimp only [trivialQuotientStackObj]
      rw [(trivialTorsor_isFppfGTorsor G P).2.2.2, Category.comp_id])

set_option backward.isDefEq.respectTransparency false in
/-- Translation isomorphism between trivial-torsor objects over `T` induced by a point `e : T ⟶ G`
with `p = lift e p' ≫ γ[G, P]`. -/
def trivialQuotientStackObjAtTranslationIso {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    (e : T ⟶ G) (p p' : T ⟶ P) (hp : p = lift e p' ≫ γ[G, P]) :
    trivialQuotientStackObjAt G P T p ≅ trivialQuotientStackObjAt G P T p' :=
  letI : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
  let q₁ := trivialQuotientStackObjAt G P T p
  let q₂ := trivialQuotientStackObjAt G P T p'
  let s₂ : T ⟶ q₂.E := lift e (TauCeti.freeModι G T) ≫ γ[G, G ⊗ T]
  quotientStackObjIsoOfSections q₁ q₂
    (TauCeti.freeModι G T) (freeModι_trivialQuotientStackObjAt G P T p).1
    s₂ (by
      dsimp only [s₂, q₂]
      rw [Category.assoc, q₂.isTorsor.actOver, ← Category.assoc, lift_snd,
        (freeModι_trivialQuotientStackObjAt G P T p').1])
    (by
      dsimp only [q₂]
      rw [(freeModι_trivialQuotientStackObjAt G P T p).2, hp]
      dsimp only [s₂]
      have hsmul : γ[G, G ⊗ T] ≫ q₂.eps = (G ◁ q₂.eps) ≫ γ[G, P] := by
        let : ModObj G (G ⊗ T) := TauCeti.freeModObj G T
        let : ModObj G (G ⊗ P) := TauCeti.freeModObj G P
        have : IsModHom G (G ◁ p') := ((TauCeti.freeMod G).map p').isModHom
        have : IsModHom G γ[G, P] := (trivialTorsor_isFppfGTorsor G P).2.1
        have : IsModHom G q₂.eps := by
          show IsModHom G ((G ◁ p') ≫ γ[G, P])
          infer_instance
        exact IsModHom.smul_hom
      rw [Category.assoc, hsmul, lift_whiskerLeft_assoc,
        (freeModι_trivialQuotientStackObjAt G P T p').2])

set_option backward.isDefEq.respectTransparency false in
/-- The translation isomorphism of `trivialQuotientStackObjAt` sends the unit section to the
`e`-translate of the unit section. -/
theorem trivialQuotientStackObjAtTranslationIso_hom_u_section {S : Scheme.{u}} (G P T : Over S)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    (e : T ⟶ G) (p p' : T ⟶ P) (hp : p = lift e p' ≫ γ[G, P]) :
    TauCeti.freeModι G T ≫ (trivialQuotientStackObjAtTranslationIso G P T e p p' hp).hom.u =
      lift e (TauCeti.freeModι G T) ≫ (TauCeti.freeModObj G T).smul := by
  dsimp only [trivialQuotientStackObjAtTranslationIso]
  exact quotientStackObjIsoOfSections_hom_u_section _ _ _ _ _ _ _

end TrivialGeometricQuotient

section TotalSpacePoints

/-- Unfolding formula for `totalSpaceSectionPoint`. -/
theorem totalSpaceSectionPoint_def {V : Scheme.{u}} (M : FiniteLocallyFreeSheaf V) (T : Over V)
    (s : Γ((Scheme.Modules.pullback T.hom).obj M.obj, ⊤)) :
    totalSpaceSectionPoint M T s =
      (totalSpaceHomEquiv M T).symm
        (((Scheme.Modules.pullback T.hom).obj M.obj).unitHomEquivTop.symm s) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a section along `g : T' ⟶ T` corresponds to precomposing the total-space point
with `g`. -/
theorem totalSpaceSectionPoint_restrict {V : Scheme.{u}} (M : FiniteLocallyFreeSheaf V)
    {T' T : Over V} (g : T' ⟶ T)
    (s : Γ((Scheme.Modules.pullback T.hom).obj M.obj, ⊤)) :
    totalSpaceSectionPoint M T' (M.obj.bigPresheaf.presheaf.map g.op s) =
      g ≫ totalSpaceSectionPoint M T s := by
  obtain ⟨e, he⟩ := exists_bigPresheaf_iso_pullbackSectionsPresheaf M
  show (totalSpaceHomEquiv M T').symm
      (((Scheme.Modules.pullback T'.hom).obj M.obj).unitHomEquivTop.symm
        (M.obj.bigPresheaf.presheaf.map g.op s)) =
    g ≫ (totalSpaceHomEquiv M T).symm
      (((Scheme.Modules.pullback T.hom).obj M.obj).unitHomEquivTop.symm s)
  rw [← he (op T) s, ← he (op T') (M.obj.bigPresheaf.presheaf.map g.op s)]
  rw [comp_totalSpaceHomEquiv_symm_apply M g (e.hom.app (op T) s)]
  congr 1
  exact (ConcreteCategory.congr_hom (e.hom.naturality g.op) s).trans
    (pullbackSectionsPresheaf_obj_map_apply M g.op (e.hom.app (op T) s))

set_option backward.isDefEq.respectTransparency false in
/-- For `d : M₀ ⟶ M₁`, the total-space point of `d(e) + s'` is the translate of the point of `s'`
by the point of `e`. -/
theorem totalSpaceSectionPoint_translation {V : Scheme.{u}} {M₀ M₁ : FiniteLocallyFreeSheaf V}
    (d : M₀ ⟶ M₁) (T : Over V)
    (e : Γ((Scheme.Modules.pullback T.hom).obj M₀.obj, ⊤))
    (s' : Γ((Scheme.Modules.pullback T.hom).obj M₁.obj, ⊤)) :
    letI : GrpObj (vectorBundleTranslationAction d).1.X := (vectorBundleTranslationAction d).1.grp
    letI : ModObj (vectorBundleTranslationAction d).1.X (vectorBundleTranslationAction d).2.X :=
      (vectorBundleTranslationAction d).2.mod
    totalSpaceSectionPoint M₁ T (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ e + s') =
      lift (totalSpaceSectionPoint M₀ T e) (totalSpaceSectionPoint M₁ T s') ≫
        γ[(vectorBundleTranslationAction d).1.X, (vectorBundleTranslationAction d).2.X] := by
  apply (totalSpaceHomEquiv M₁ T).injective
  dsimp only [totalSpaceSectionPoint]
  simp only [Equiv.apply_symm_apply, unitHomEquivTop_symm_add]
  have hd : ((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm
      (((Scheme.Modules.pullback T.hom).map d.hom).app ⊤ e) =
    ((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e ≫
      (Scheme.Modules.pullback T.hom).map d.hom := by
    apply ((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  rw [hd]
  have hsmul : totalSpaceHomEquiv M₁ T
      (lift ((totalSpaceHomEquiv M₀ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e))
        ((totalSpaceHomEquiv M₁ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm s')) ≫
        γ[(vectorBundleTranslationAction d).1.X, (vectorBundleTranslationAction d).2.X]) =
      (show 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj M₁.obj from
        ((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e ≫
          (Scheme.Modules.pullback T.hom).map d.hom) +
      (show 𝟙_ T.left.Modules ⟶ (Scheme.Modules.pullback T.hom).obj M₁.obj from
        ((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm s') := by
    have h1 := totalSpaceHomEquiv_lift_comp_add M₁
      ((totalSpaceHomEquiv M₀ T).symm
        (((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e) ≫
        (MorphismProperty.Over.forget _ _ V).map ((totalSpaceScheme V).map d))
      ((totalSpaceHomEquiv M₁ T).symm
        (((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm s'))
    have h2 : lift ((totalSpaceHomEquiv M₀ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e))
        ((totalSpaceHomEquiv M₁ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm s')) ≫
        γ[(vectorBundleTranslationAction d).1.X, (vectorBundleTranslationAction d).2.X] =
      lift ((totalSpaceHomEquiv M₀ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₀.obj).unitHomEquivTop.symm e) ≫
          (MorphismProperty.Over.forget _ _ V).map ((totalSpaceScheme V).map d))
        ((totalSpaceHomEquiv M₁ T).symm
          (((Scheme.Modules.pullback T.hom).obj M₁.obj).unitHomEquivTop.symm s')) ≫
        AddMonObj.add :=
      lift_whiskerRight_assoc _ _ _ _
    rw [h2, h1, totalSpaceHomEquiv_comp_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hsmul.symm

end TotalSpacePoints

end HodgeAtoms.Stack

end
