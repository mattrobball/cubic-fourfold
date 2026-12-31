module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The two routes from the pulled-back chart to the coarse scheme of `W` agree. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_coarse_compatibility"]
theorem wellNighAffine_coarseInduced_etale_coarseCompatibility
    {W' W : StackInGroupoids.{u}} {V P U' U : Scheme.{u}}
    {v : StackInGroupoids.Hom (schemeStack V) W}
    {vP : StackInGroupoids.Hom (schemeStack P) W'}
    {w' : StackInGroupoids.Hom W' (schemeStack U')}
    {w : StackInGroupoids.Hom W (schemeStack U)}
    {g : StackInGroupoids.Hom W' W}
    {gP : P ⟶ V} {m : U' ⟶ U}
    {Bs : Scheme.{u}} {G G' : Stacks.Groupoids.GroupoidScheme Bs} {F : G'.Hom G}
    {eU : G.objects.left ≅ V} {eP : G'.objects.left ≅ P}
    {q : G.objects.left ⟶ U} {pP : G'.objects.left ⟶ U'}
    (hobj : F.mapObjects.left = eP.hom ≫ gP ≫ eU.inv)
    (hsquare : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp g)
      ((ofPresheafHom (yoneda.map gP)).vcomp v)))
    (hmodq : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (ofPresheafHom (yoneda.map (eU.inv ≫ q)))))
    (hmodp : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp w')
      (ofPresheafHom (yoneda.map (eP.inv ≫ pP)))))
    (hm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w'.vcomp (ofPresheafHom (AlgSpace.ofScheme.map m).hom))
      (g.vcomp w))) :
    pP ≫ m = F.mapObjects.left ≫ q := by
  obtain ⟨Γsq⟩ := hsquare
  obtain ⟨Γq⟩ := hmodq
  obtain ⟨Γp⟩ := hmodp
  obtain ⟨Γm⟩ := hm
  rw [AlgSpace.ofScheme_map_hom] at Γm
  obtain ⟨Γp_rev⟩ := strongTransModification_symm_ofPresheaf
    (B := (schemeStack U').toSchPseudofunctor) Γp
  have step1 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map (eP.inv ≫ pP))).vcomp (ofPresheafHom (yoneda.map m)))
      ((vP.vcomp w').vcomp (ofPresheafHom (yoneda.map m))) :=
    (Pseudofunctor.StrongTrans.whiskerRight ⟨Γp_rev⟩
      (ofPresheafHom (yoneda.map m))).as
  have step2 : Pseudofunctor.StrongTrans.Modification
      ((vP.vcomp w').vcomp (ofPresheafHom (yoneda.map m)))
      (vP.vcomp (w'.vcomp (ofPresheafHom (yoneda.map m)))) :=
    (Pseudofunctor.StrongTrans.associator vP w'
      (ofPresheafHom (yoneda.map m))).hom.as
  have step3 : Pseudofunctor.StrongTrans.Modification
      (vP.vcomp (w'.vcomp (ofPresheafHom (yoneda.map m))))
      (vP.vcomp (g.vcomp w)) :=
    (Pseudofunctor.StrongTrans.whiskerLeft vP ⟨Γm⟩).as
  have step4 : Pseudofunctor.StrongTrans.Modification
      (vP.vcomp (g.vcomp w)) ((vP.vcomp g).vcomp w) :=
    (Pseudofunctor.StrongTrans.associator vP g w).inv.as
  have step5 : Pseudofunctor.StrongTrans.Modification
      ((vP.vcomp g).vcomp w)
      (((ofPresheafHom (yoneda.map gP)).vcomp v).vcomp w) :=
    (Pseudofunctor.StrongTrans.whiskerRight ⟨Γsq⟩ w).as
  have step6 : Pseudofunctor.StrongTrans.Modification
      (((ofPresheafHom (yoneda.map gP)).vcomp v).vcomp w)
      ((ofPresheafHom (yoneda.map gP)).vcomp (v.vcomp w)) :=
    (Pseudofunctor.StrongTrans.associator (ofPresheafHom (yoneda.map gP)) v w).hom.as
  have step7 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map gP)).vcomp (v.vcomp w))
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map (eU.inv ≫ q)))) :=
    (Pseudofunctor.StrongTrans.whiskerLeft (ofPresheafHom (yoneda.map gP)) ⟨Γq⟩).as
  have Γtot : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map (eP.inv ≫ pP))).vcomp (ofPresheafHom (yoneda.map m)))
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map (eU.inv ≫ q)))) :=
    step1.vcomp (step2.vcomp (step3.vcomp (step4.vcomp (step5.vcomp (step6.vcomp step7)))))
  have comp1 : Pseudofunctor.StrongTrans.Modification
      (ofPresheafHom (yoneda.map (eP.inv ≫ pP) ≫ yoneda.map m))
      ((ofPresheafHom (yoneda.map (eP.inv ≫ pP))).vcomp (ofPresheafHom (yoneda.map m))) :=
    (Pseudofunctor.ofPresheafMapComp _ _).hom.as
  have comp2 : Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map gP)).vcomp
        (ofPresheafHom (yoneda.map (eU.inv ≫ q))))
      (ofPresheafHom (yoneda.map gP ≫ yoneda.map (eU.inv ≫ q))) :=
    (Pseudofunctor.ofPresheafMapComp _ _).inv.as
  have hpresh : yoneda.map (eP.inv ≫ pP) ≫ yoneda.map m =
      yoneda.map gP ≫ yoneda.map (eU.inv ≫ q) :=
    Pseudofunctor.eq_of_ofPresheafMap_modification (comp1.vcomp (Γtot.vcomp comp2))
  have hsch : (eP.inv ≫ pP) ≫ m = gP ≫ (eU.inv ≫ q) := by
    have h2 : yoneda.map ((eP.inv ≫ pP) ≫ m) = yoneda.map (gP ≫ (eU.inv ≫ q)) := by
      rw [Functor.map_comp, Functor.map_comp]
      exact hpresh
    have h3 : (yoneda.map ((eP.inv ≫ pP) ≫ m)).app (Opposite.op P) (𝟙 P) =
        (yoneda.map (gP ≫ (eU.inv ≫ q))).app (Opposite.op P) (𝟙 P) := by
      rw [h2]
    simpa using h3
  rw [hobj]
  have key := congrArg (fun f : P ⟶ U => eP.hom ≫ f) hsch
  simp only [CategoryTheory.Category.assoc] at key
  simpa [CategoryTheory.Category.assoc] using key

end HodgeAtoms.Stack
