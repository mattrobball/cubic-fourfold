module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasicoherentCoprod
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A small coproduct of copies of a single quasi-coherent module on a small site is quasi-coherent, using the same presenting cover for all the summands. -/
theorem frameCoproductQuasicoherent
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} [HasSheafify J AddCommGrpCat.{1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ U : C, HasSheafify (J.over U) AddCommGrpCat.{1}]
    [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{1}]
    {F G : SheafOfModules.{1} R} (hF : F.IsQuasicoherent)
    (I : Type) (e : (∐ fun _ : I => F) ≅ G) : G.IsQuasicoherent := by
  obtain ⟨q⟩ := hF.nonempty_quasicoherentData
  let P : ULift.{1} I → SheafOfModules.{1} R := fun _ => F
  let u : (∐ P) ≅ G := Sigma.reindex Equiv.ulift (fun _ : I => F) ≪≫ e
  refine Stacks.SheafOfModules.isQuasicoherent_of_coprod_presentations G q.X q.coversTop
    (fun i (_ : ULift.{1} I) => F.over (q.X i)) (fun i _ => q.presentation i) ?_
  intro i
  let L := SheafOfModules.overFunctor.{1} R (q.X i)
  have : PreservesColimitsOfSize.{1,1} L :=
    Stacks.SheafOfModules.preservesColimits_overFunctor_of_small R (q.X i)
  exact (PreservesCoproduct.iso L P).symm ≪≫ L.mapIso u

set_option backward.isDefEq.respectTransparency false in
/-- The direct image of the unit module of an affine atlas is quasi-coherent. -/
theorem frameAtlasModuleQuasicoherent
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (p : SmoothAtlas X.toSchPseudofunctor) (hp : IsRepresentableWith affineOverTest p.map) :
    ((Sheaf.moduleDirectImage.{1}
      (inducedEtaleRingedToposMorphism p.map hX (schemeStack_isDeligneMumford p.U))).obj
      (𝟙_ (DifferentialStackModules (schemeStack p.U)))).IsQuasicoherent := by
  apply affine_moduleDirectImage_isQuasicoherent p.map hX (schemeStack_isDeligneMumford p.U) hp
  exact inferInstanceAs (SheafOfModules.unit (ringCatSheaf
    (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor))).IsQuasicoherent

set_option backward.isDefEq.respectTransparency false in
/-- Natural transport on simultaneous affine test sections of quasi-coherent tensors gives compatible linearizations of the tensor functor and the coaction. -/
theorem frameSectionTensorLinearization
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X)
    (δ : N ⟶ tensorRight (ModuleCat.of ℂ H) ⋙ N)
    (hq : ∀ Z, (N.obj Z).IsQuasicoherent)
    (c : ∀ Z, FrameSectionTransport hM fr.g.left (N.obj Z))
    (hn : ∀ {Z Z'} (g : Z ⟶ Z'), FrameSectionTransportMorphism (c Z) (c Z') (N.map g))
    (hd : ∀ Z, FrameSectionTransportMorphism (c Z) (c ((tensorRight (ModuleCat.of ℂ H)).obj Z))
      (δ.app Z)) :
    ∃ (lin : ∀ Z, DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht (N.obj Z)),
    (∀ {Z Z'} (g : Z ⟶ Z'),
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (N.map g) ≫
      (lin Z').lin.hom = (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (N.map g)) ∧
    (∀ Z,
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (δ.app Z) ≫
      (lin ((tensorRight (ModuleCat.of ℂ H)).obj Z)).lin.hom =
      (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (δ.app Z)) := by
  choose b hb using fun Z => frameTransportOfSections (c Z) (hq Z)
  have comm (Z W : ModuleCat.{0} ℂ) (f : N.obj Z ⟶ N.obj W)
      (hf : FrameSectionTransportMorphism (c Z) (c W) f) :
      FrameTransportMorphism (b Z) (b W) f :=
    frameTransportOfSectionMorphism (c Z) (c W) (b Z) (b W) (hb Z) (hb W) f hf
  exact frameTransportTensorLinearization hM a hG ht fr N δ b
    (fun {Z W} g => comm Z W (N.map g) (hn g))
    (fun Z => comm Z ((tensorRight (ModuleCat.of ℂ H)).obj Z) (δ.app Z) (hd Z))

end HodgeAtoms
