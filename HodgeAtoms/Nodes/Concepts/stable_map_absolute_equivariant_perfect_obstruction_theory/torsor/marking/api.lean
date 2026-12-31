module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_naturality
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import all HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
/-- Cancel the target comparison in a square with two marked endpoints. -/
theorem markingSquare_iff_comp_inv {C : Type*} [Category* C] {v w x y z t : C}
    (i : v ⟶ w) (j : x ⟶ y) (h : v ⟶ x) (a : w ≅ z) (b : y ≅ t) (f : z ≅ t) :
    CommSq (i ≫ a.hom) h f.hom (j ≫ b.hom) ↔
      i ≫ (a ≪≫ f ≪≫ b.symm).hom = h ≫ j := by
  rw [← cancel_mono b.hom]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨fun t => by simpa only [Category.assoc] using t.w,
    fun t => ⟨by simpa only [Category.assoc] using t⟩⟩

/-- A map into a restricted linearization is compatible precisely when the square
with the two cell comparisons commutes. -/
theorem fixedModuleDescentIso_iff_commSq
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (M : DifferentialStackModules X)
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M)
    {N : DifferentialStackModules F} (j : N ⟶ (dmModulePullback i hX hF).obj M)
    (θ : (dmModulePullback p' hF hTF).obj N ⟶ (dmModulePullback a' hF hTF).obj N) :
    let ca := dmModuleSquareOfCell i p' p h before hX hF hTX hTF
    let cb := dmModuleSquareOfCell i a' a h after hX hF hTX hTF
    let L := dmModulePullback p' hF hTF
    let U := dmModulePullback a' hF hTF
    CommSq (L.map j ≫ ca.hom.app M) θ ((dmModulePullback h hTX hTF).map δ.hom)
      (U.map j ≫ cb.hom.app M) ↔
    L.map j ≫ (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ).hom =
      θ ≫ U.map j := by
  intro ca cb L U
  exact markingSquare_iff_comp_inv (L.map j) (U.map j) θ (ca.app M) (cb.app M)
    ((dmModulePullback h hTX hTF).mapIso δ)

/-- A compatible map to the restricted linearization satisfies the two-cell marking. -/
theorem DmTorsorModuleMarking_iff
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X) (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    {N : DifferentialStackModules Z} {M : DifferentialStackModules X.X}
    (j : (dmModulePullback c hZ hP).obj N ⟶ (dmModulePullback p hX hP).obj M)
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj M ≅
      (dmModulePullback act.smul hX hGX).obj M) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    let e := fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X)
      act.smul a b O.before O.afterAction hX hP hGX hR M l
    DmTorsorModuleMarking c p act O hX hP hZ hGX j l ↔
      (dmModulePullback a hP hR).map j ≫ e.hom = θ.hom.app N ≫ (dmModulePullback b hP hR).map j := by
  intro R hR a b θ e
  exact fixedModuleDescentIso_iff_commSq p O.transition
    (groupSchemeActionProjectionPseudofunctor G X) act.smul a b O.before O.afterAction
    hX hP hGX hR M l j (θ.hom.app N)

end HodgeAtoms
