module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.groupToBase
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_descends_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization.api

/-!
# Descent of an equivariant conormal surjection, from the linearizations
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

seal HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension sliceExtensionTotalComparison
/-- A linearization over the trivial action, written with the projection in place of the action. -/
private theorem exists_projection_linearization {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (ε : T ≅ G) (hF : IsDeligneMumford (OnBase F).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (D : StackFiniteLocallyFreeModule (stackActionQuotient G F Triv[G, F]).X)
    {M C : DifferentialStackModules (OnBase F).X} (q : M ⟶ C)
    (δ : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G F Triv[G, F]).left D)) ≅ M)
    (p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (hp : p = groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    {E : DifferentialStackModules (groupSchemeActionProduct T.X (OnBase F)).X}
    (b₁ b₂ : (dmModulePullback p hF hGF).obj C ⟶ E) [IsIso b₁] [IsIso b₂]
    (a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (hpa : a = p) (ha : a = (trivialDmStackGroupAction T F).smul)
    (w : StackActionQuotientLabelledCellWitness G F T ε p a hp ha)
    (lin : (dmModulePullback p hF hGF).obj M ≅ (dmModulePullback a hF hGF).obj M)
    (hlin : IsQuotientModuleLinearization (stackActionQuotientAtlasMap G F Triv[G, F]).left p a hF hGF
      D M δ w.cell lin)
    (linC : (dmModulePullback p hF hGF).obj C ≅ (dmModulePullback a hF hGF).obj C)
    (hC : HEq linC (asIso b₁ ≪≫ (asIso b₂).symm))
    (h : (dmModulePullback p hF hGF).map q ≫ linC.hom =
      lin.hom ≫ (dmModulePullback a hF hGF).map q) :
    ∃ (w' : StackActionQuotientLabelledCellWitness G F T ε p p hp (hpa.symm.trans ha))
      (lin' : (dmModulePullback p hF hGF).obj M ≅ (dmModulePullback p hF hGF).obj M),
      IsQuotientModuleLinearization (stackActionQuotientAtlasMap G F Triv[G, F]).left p p hF hGF
        D M δ w'.cell lin' ∧
      (dmModulePullback p hF hGF).map q ≫ b₁ =
        lin'.hom ≫ (dmModulePullback p hF hGF).map q ≫ b₂ := by
  subst hpa
  obtain rfl := eq_of_heq hC
  refine ⟨w, lin, hlin, ?_⟩
  have h' := congrArg (· ≫ b₂) h
  simpa only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id] using h'

/-- Let a smooth affine group `G` act trivially on `F` and let `α` be an equivariant closed immersion
of `F` into `X`. An equivariant surjection from the pullback of the dual of `N` to the conormal module of
`F` in `X`, for the linearizations over a group `T` isomorphic to `G`, descends to a surjection from the
dual of `N` to the conormal sheaf of the map of quotients. -/
theorem exists_descendedConormalSurjection_of_linearization {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (F X : FppfSliceStack S) (T : Grp (Over S)) [Flat T.X.hom] (ε : T ≅ G)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (α : (Triv[G, F]).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : i = coherentActionUnderlyingMap G F Triv[G, F] X A α)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := T.X) (OnBase F).toBase))
    (closedQ : Stack.IsClosedImmersion (stackActionQuotientMap G F X Triv[G, F] A α).left)
    (lift : ∀ (U : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack U)
        (stackActionQuotient G X A).X), IsRepresentableWith (HoldsViaSome @Smooth) s →
      ∃ (U₁ : Scheme.{u}) (s₁ : StackInGroupoids.Hom (schemeStack U₁) (OnBase X).X)
        (b : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G X A).left).obj
          (schemePointObject s₁) ⟶ schemePointObject s),
        IsRepresentableWith (HoldsViaSome @Smooth) s₁ ∧ Smooth (show U₁ ⟶ U from b.base) ∧
          Surjective (show U₁ ⟶ U from b.base)) :
    let A' := A.restrictGroup (yonedaGrp.map ε.hom)
    let α' := restrictTrivialEquivariant ε.hom F X A α
    let d := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[T, F]).restrict ▸ A'.restrict ▸
            (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
      (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
      (c : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hGF hGGF
        (dmConormalModule i.left hX hF))
      (l : DmStackModuleLinearization S T.X hF (trivialDmStackGroupAction T F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
      (_ : IsCoherentFixedConormal A' α' i e vertical hF hX hGF hGX hGGF ⟨_, _, d, c, l⟩)
      (M : DifferentialStackModules (OnBase F).X)
      (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hGF).obj M ≅
        (dmModulePullback (trivialDmStackGroupAction T F).smul hF hGF).obj M)
      (q : M ⟶ dmConormalModule i.left hX hF) (_ : Epi q)
      (_ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)) hF hGF).map q ≫
          c.lin.hom = lin.hom ≫ (dmModulePullback (trivialDmStackGroupAction T F).smul hF hGF).map q)
      (N : StackFiniteLocallyFreeModule (stackActionQuotient G F Triv[G, F]).X)
      (δ : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap G F Triv[G, F]).left (stackFiniteLocallyFree_dual N))) ≅ M)
      (_ : IsLabelledQuotientModuleLinearization G F T ε hF hGF (stackFiniteLocallyFree_dual N) M δ lin),
      ∃ Q : StackConormalSurjection (stackActionQuotientMap G F X Triv[G, F] A α).left N,
        ConormalSurjectionLiesOver (i := i.left) (hF := hF) (hX := hX)
          (stackActionQuotientAtlasMap G F Triv[G, F]).left (stackActionQuotientAtlasMap G X A).left
          Q (OnBase X).toBase δ (q ≫ d) := by
  intro A' α' d e vertical c l hc M lin q hq equivariant N δ hN
  have hd := (IsCoherentFixedConormal_def A' α' i e vertical hF hX hGF hGX hGGF _).1 hc
  have sq := hd.2.2.2.2.2.2.2.2.2.2
  have hl := (IsCoherentFixedConormalLinearization_def A' α' i e vertical hF hX hGF hGX hGGF _).1
    sq.2.2.2.2
  let p := groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
  let g := groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
  let j := (groupSchemeActionProductMap T.X i).left
  let a := (coherentActionMorphism A').left
  let c₁ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      p.vcomp i.left, j.vcomp g) := eqToIso (groupSchemeActionProductMap_projections T.X i).2.symm
  let c₂ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
      p.vcomp i.left, j.vcomp a) :=
    Bicategory.whiskerRightIso (trivialCoherentActionUnitCell T F) i.left ≪≫
      coherentActionMorphismCell Triv[T, F] A' α' i e vertical
  let b₁ := dmConormalBaseChange hF hX hGF hGX i.left g p j c₁
  let b₂ := dmConormalBaseChange hF hX hGF hGX i.left a p j c₂
  exact hl.elim fun iso₁ rest => rest.elim fun iso₂ hC =>
    ((isLabelledQuotientModuleLinearization_iff G F T ε hF hGF (stackFiniteLocallyFree_dual N)
      M δ lin).1 hN).elim fun w hw =>
    (exists_projection_linearization G F T ε hF hGF (stackFiniteLocallyFree_dual N) q δ p rfl
      b₁ b₂ (trivialDmStackGroupAction T F).smul (trivialDmStackGroupAction_smul_eq_proj T F)
      rfl w lin hw c.lin hC.1 equivariant).elim fun w' rest' =>
    rest'.elim fun lin' h =>
      exists_descendedConormalSurjection_of_labelledCell G F X T ε A α i hi hF hX hGF hGX e vertical
        hd.2.1 closedQ sq.1 sq.2.1 sq.2.2.1 sq.2.2.2.1 lift M q hq N δ w' lin' h.1 b₁ b₂
        (dmConormalBaseChange_spec hF hX hGF hGX i.left g p j c₁)
        (dmConormalBaseChange_spec hF hX hGF hGX i.left a p j c₂) h.2

end HodgeAtoms
