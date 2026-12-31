module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.section_pair_point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation3 (prettyPrint := false) "sp(" U "," p ")" =>
  (⟨_, show ULift (Discrete (_ ⟶ U)) from ⟨⟨p⟩⟩⟩ :
    (schemeStack U).toSchPseudofunctor.CoGrothendieck)

local notation3 (prettyPrint := false) "obj(" F "," U "," j "," h ")" =>
  (⟨AlgSpace.ofScheme.obj U, j, h⟩ : AlgebraicSpaceEtaleObject (F).toSchPseudofunctor)

local notation3 (prettyPrint := false) "evalInv(" X "," U "," s ")" =>
  (ι (X).toSchPseudofunctor U).map
    (((s).2.inv.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))))


local notation3 (prettyPrint := false) "tot(" f ")" => Pseudofunctor.CoGrothendieck.map f

/-- A commuting square of the evaluated arrows induces the section-pair
identity for the source restriction and target postcomposition. -/
theorem sectionPair_square_of_chart_arrows
    {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {U T : Scheme.{u}} (j : StackInGroupoids.Hom (schemeStack U) F)
    (C : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (t : StackInGroupoids.Hom (schemeStack T) X)
    (D : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hj' : IsRepresentableWith (HoldsViaSome @Etale) ((ofPresheafHom C.chart.inv.hom).vcomp C.object.v))
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (s : (sectionPairPresheaf i obj(X,T,t,ht) hX hF).obj (op obj(F,U,j,hj)))
    (s' : (sectionPairPresheaf i D.object hX hF).obj (op C.object))
    (a : sp(T, s.1.hom.app (op U) (𝟙 U)) ⟶ sp(T, 𝟙 T))
    (a' : (tot(ofPresheafHom s'.1.hom)).obj (⟨C.U, ULift.up (Discrete.mk (C.chart.inv.hom.app (op C.U) (𝟙 C.U)))⟩ : (ofAlgSpace C.object.V).toSchPseudofunctor.CoGrothendieck) ⟶
      (⟨D.U, ULift.up (Discrete.mk (D.chart.inv.hom.app (op D.U) (𝟙 D.U)))⟩ : (ofAlgSpace D.object.V).toSchPseudofunctor.CoGrothendieck))
    (f : C.object ⟶ obj(F,U,j,hj))
    (r : D.object ⟶ obj(X,T,t,ht))
    (l : sp(U, f.φ.hom.app (op C.U) (C.chart.inv.hom.app (op C.U) (𝟙 C.U))) ⟶ sp(U, 𝟙 U))
    (m : sp(T, r.φ.hom.app (op D.U) (D.chart.inv.hom.app (op D.U) (𝟙 D.U))) ⟶ sp(T, 𝟙 T))
    (comm : (tot(i)).map ((ι F.toSchPseudofunctor C.U).map (f.α (op C.U) (C.chart.inv.hom.app (op C.U) (𝟙 C.U))).hom ≫
          (tot(j)).map l) ≫ evalInv(X,U,s) ≫ (tot(t)).map a =
      ((ι X.toSchPseudofunctor C.U).map
        ((s'.2.inv.as.app ⟨op C.U⟩).toNatTrans.app (ULift.up (Discrete.mk (C.chart.inv.hom.app (op C.U) (𝟙 C.U))))) ≫ (tot(D.object.v)).map a') ≫
        (ι X.toSchPseudofunctor D.U).map (r.α (op D.U) (D.chart.inv.hom.app (op D.U) (𝟙 D.U))).hom ≫ (tot(t)).map m) :
    ((sectionPairFunctor i hX hF).map r).hom.app (op C.object) s' =
      (sectionPairPresheaf i obj(X,T,t,ht) hX hF).map f.op s := by
  let v : StackInGroupoids.Hom (schemeStack U) (schemeStack T) := ofPresheafHom s.1.hom
  let w : StackInGroupoids.Hom (ofAlgSpace D.object.V) (schemeStack T) := ofPresheafHom r.φ.hom
  have hs := coGrothendieck_map_modification_naturality
    (j.vcomp i) (v.vcomp t) s.2.inv l
  have hr := coGrothendieck_map_modification_naturality D.object.v (w.vcomp t) r.iso.hom a'
  rw [map_vcomp_map, map_vcomp_map] at hs
  rw [map_vcomp_map] at hr
  let j' := (ofPresheafHom C.chart.inv.hom).vcomp C.object.v
  let g : obj(F,C.U,j',hj') ⟶ C.object := ⟨C.chart.inv, Iso.refl _⟩
  have : IsIso g.φ := by change IsIso C.chart.inv; infer_instance
  have := etaleSiteHom_isIso_of_underlying_isIso g
  apply (show Function.Injective ((sectionPairPresheaf i obj(X,T,t,ht) hX hF).map g.op) from
    (CategoryTheory.isIso_iff_bijective _).mp inferInstance |>.1)
  refine sectionPair_ext_of_point_arrow i hX hF j' t hj' ht _ _
    ((tot(w)).map a' ≫ m) ((tot(v)).map l ≫ a) ?_
  let x := (sp(U, f.φ.hom.app (op C.U) (C.chart.inv.hom.app (op C.U) (𝟙 C.U))))
  let y := (tot(ofPresheafHom s'.1.hom)).obj (⟨C.U, ULift.up (Discrete.mk (C.chart.inv.hom.app (op C.U) (𝟙 C.U)))⟩ : (ofAlgSpace C.object.V).toSchPseudofunctor.CoGrothendieck)
  let L := (ι X.toSchPseudofunctor C.U)
  let del := (s.2.inv.as.app ⟨op C.U⟩).toNatTrans.app x.fiber
  let eps := (s'.2.inv.as.app ⟨op C.U⟩).toNatTrans.app (ULift.up (Discrete.mk (C.chart.inv.hom.app (op C.U) (𝟙 C.U))))
  let mu := (f.α (op C.U) (C.chart.inv.hom.app (op C.U) (𝟙 C.U))).hom
  let nu := (r.α (op C.U) y.fiber.down.as).hom
  change L.map ((i.app ⟨op C.U⟩).toFunctor.map (g.α (op C.U) (𝟙 C.U)).hom ≫ eps ≫ nu) ≫ (tot(t)).map ((tot(w)).map a' ≫ m) =
    L.map ((i.app ⟨op C.U⟩).toFunctor.map (g.α (op C.U) (𝟙 C.U)).hom ≫ (i.app ⟨op C.U⟩).toFunctor.map mu ≫ del) ≫ (tot(t)).map ((tot(v)).map l ≫ a)
  have hg : (g.α (op C.U) (𝟙 C.U)).hom = 𝟙 _ := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp g.iso ⟨op C.U⟩)).hom.app
      (ULift.up (Discrete.mk (𝟙 C.U))) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  rw [hg]
  have comp (S : Scheme.{u}ᵒᵖ) (z : D.object.V.obj.obj S) :
      (r.α S z).hom = (r.iso.hom.as.app ⟨S⟩).toNatTrans.app (ULift.up (Discrete.mk z)) := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp r.iso ⟨S⟩)).hom.app
      (ULift.up (Discrete.mk z)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rw [comp, CategoryTheory.Functor.map_comp (tot(i)), coGrothendieck_map_ι_map,
    Category.assoc, Category.assoc, reassoc_of% hs] at comm
  rw [reassoc_of% hr] at comm
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_comp, Category.assoc]
  unfold nu
  rw [comp]
  exact comm.symm

end HodgeAtoms.Stack
