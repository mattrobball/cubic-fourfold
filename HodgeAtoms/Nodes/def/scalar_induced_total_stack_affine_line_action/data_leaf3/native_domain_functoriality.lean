module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_domain_scalar_arrow
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe w vc uc

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

local notation "O" => (forget X).op ⋙ R
local notation "S" => scalarProdPseudofunctor O P

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "πD" => map prE ⋙ πE
local notation "πD₂" => map prD ⋙ πD

set_option backward.isDefEq.respectTransparency false in
def scalarDomainComparisonHom {a b : (D).CoGrothendieck} (f : a ⟶ b) :
    scalarDomainComparisonObj a ⟶ scalarDomainComparisonObj b :=
  let k := (totalStackComparison P).map ((map prE).map f)
  ⟨k.base, (Discrete.eqToHom (private_decl% (scalarDomainComparison_scalar f)), k.fiber)⟩

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_domain_functoriality"]
theorem scalarDomainComparison_laws :
    (∀ a : (D).CoGrothendieck, scalarDomainComparisonHom (𝟙 a) =
      𝟙 (scalarDomainComparisonObj a)) ∧
    (∀ {a b c : (D).CoGrothendieck} (f : a ⟶ b) (g : b ⟶ c),
      scalarDomainComparisonHom (f ≫ g) =
        scalarDomainComparisonHom f ≫ scalarDomainComparisonHom g) := by
  have hobj : ∀ x : (D).CoGrothendieck,
      ((totalStackComparison P).obj ((map prE).obj x)).fiber = x.fiber.snd.fiber := by
    intro x
    rfl
  have hbaseObj : ∀ x : (D).CoGrothendieck,
      ((totalStackComparison P).obj ((map prE).obj x)).base =
        (scalarDomainComparisonObj x).base := by
    intro x
    rfl
  have hSmap_obj : ∀ {T U : X.CoGrothendieckᵒᵖ} (u : T ⟶ U)
      (z : (scalarProdPseudofunctor ((forget X).op ⋙ R) P).obj ⟨T⟩),
      (((scalarProdPseudofunctor ((forget X).op ⋙ R) P).map u.toLoc).toFunctor.obj z).2 =
        (P.map u.toLoc).toFunctor.obj z.2 := by
    intro T U u z
    simp [scalarProdPseudofunctor, CategoryTheory.LocallyDiscrete.mkPseudofunctor_map,
      CategoryTheory.Functor.toCatHom_toFunctor, CategoryTheory.Functor.prod_obj]
  have hSmap_hom : ∀ {T U : X.CoGrothendieckᵒᵖ} (u : T ⟶ U)
      {z z' : (scalarProdPseudofunctor ((forget X).op ⋙ R) P).obj ⟨T⟩}
      (k : z ⟶ z'),
      (((scalarProdPseudofunctor ((forget X).op ⋙ R) P).map u.toLoc).toFunctor.map k).2 =
        (P.map u.toLoc).toFunctor.map k.2 := by
    intro T U u z z' k
    rfl
  constructor
  · intro a
    have hk : (totalStackComparison P).map ((map prE).map (𝟙 a)) =
        𝟙 ((totalStackComparison P).obj ((map prE).obj a)) := by simp
    rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hk with ⟨hbase, hfiber⟩
    dsimp [scalarDomainComparisonHom]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
    apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    · rw [CategoryTheory.prod_comp_snd]
      rw [CategoryTheory.eqToHom_snd]
      convert hfiber using 1 <;>
        simp [scalarProdPseudofunctor, scalarDomainComparisonObj, hobj, hbaseObj,
          CategoryTheory.LocallyDiscrete.mkPseudofunctor_map, hSmap_obj,
          Pseudofunctor.CoGrothendieck.map_obj_base,
          Pseudofunctor.CoGrothendieck.map_obj_fiber,
          NatIso.prod, NatTrans.prod, CategoryTheory.Functor.toCatHom_toFunctor,
          CategoryTheory.Functor.prod_obj, CategoryTheory.Functor.prod_map,
          Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber] <;> rfl
  · intro a b c f g
    have hk : (totalStackComparison P).map ((map prE).map (f ≫ g)) =
        (totalStackComparison P).map ((map prE).map f) ≫
          (totalStackComparison P).map ((map prE).map g) := by simp
    rcases (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hk with ⟨hbase, hfiber⟩
    dsimp [scalarDomainComparisonHom]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
    apply CategoryTheory.Prod.hom_ext
    · exact Subsingleton.elim _ _
    · simp only [CategoryTheory.prod_comp_snd, CategoryTheory.eqToHom_snd]
      have hmap :
          Prod.snd (((scalarProdPseudofunctor ((forget X).op ⋙ R) P).map
                (((totalStackComparison P).map ((map prE).map f)).base.op).toLoc).toFunctor.map
                (scalarDomainComparisonHom g).fiber) =
            (P.map (((totalStackComparison P).map ((map prE).map f)).base.op).toLoc).toFunctor.map
              (scalarDomainComparisonHom g).fiber.2 := by
        exact hSmap_hom
          (T := op ((totalStackComparison P).obj ((map prE).obj b)).base)
          (U := op ((totalStackComparison P).obj ((map prE).obj a)).base)
          (u := ((totalStackComparison P).map ((map prE).map f)).base.op)
          (k := (scalarDomainComparisonHom g).fiber)
      convert hfiber using 1
      all_goals
        try rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
        repeat' rw [CategoryTheory.prod_comp_snd]
        repeat' rw [CategoryTheory.eqToHom_snd]
        try rw [hmap]
        try simp only [CategoryTheory.prod_comp_snd, CategoryTheory.eqToHom_snd, hSmap_hom]
        simp [scalarProdPseudofunctor, scalarDomainComparisonObj, hobj, hbaseObj,
          CategoryTheory.LocallyDiscrete.mkPseudofunctor_map, hSmap_obj, hSmap_hom,
          Pseudofunctor.CoGrothendieck.map_obj_base,
          Pseudofunctor.CoGrothendieck.map_obj_fiber,
          NatIso.prod, NatTrans.prod, CategoryTheory.Functor.toCatHom_toFunctor,
          CategoryTheory.Functor.prod_obj, CategoryTheory.Functor.prod_map,
          Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] <;> rfl

end HodgeAtoms.Stack
