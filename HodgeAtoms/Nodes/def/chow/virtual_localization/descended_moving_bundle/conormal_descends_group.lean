module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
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
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_descends_core
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.product_smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_atlas_smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth

/-!
# Descent of an equivariant conormal surjection along the quotient by a smooth affine group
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

seal HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension sliceExtensionTotalComparison in
/-- Let a smooth affine group `G` act trivially on `F` and let `α` be an equivariant closed immersion
of `F` into `X`. A surjection onto the conormal module which is compatible with the linearizations of the
labelled cell of `[F/G]` and of the base changes of the conormal module descends to a conormal surjection
of the map of quotients. -/
theorem exists_descendedConormalSurjection_of_labelledCell {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (F X : FppfSliceStack S) (T : Grp (Over S)) (ε : T ≅ G)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) (α : (Triv[G, F]).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : i = coherentActionUnderlyingMap G F Triv[G, F] X A α)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X) :
    let A' := A.restrictGroup (yonedaGrp.map ε.hom)
    let α' := restrictTrivialEquivariant ε.hom F X A α
    let t : StackInGroupoids.Hom (OnBase F).X
        (stackActionQuotient G F Triv[G, F]).X :=
      (stackActionQuotientAtlasMap G F Triv[G, F]).left
    let tX : StackInGroupoids.Hom (OnBase X).X
        (stackActionQuotient G X A).X :=
      (stackActionQuotientAtlasMap G X A).left
    let f : StackInGroupoids.Hom (stackActionQuotient G F Triv[G, F]).X
        (stackActionQuotient G X A).X :=
      (stackActionQuotientMap G F X Triv[G, F] A α).left
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
        (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor T.X (OnBase F)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X
        (groupSchemeActionProduct T.X (OnBase X)).X :=
      (groupSchemeActionProductMap T.X i).left
    let g₁ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X
        (OnBase X).X :=
      groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let g₂ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X
        (OnBase X).X :=
      (coherentActionMorphism A').left
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[T, F]).restrict ▸ A'.restrict ▸
            (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
      (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z)),
      let c₁ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
          p.vcomp i.left, j.vcomp g₁) :=
        eqToIso (groupSchemeActionProductMap_projections T.X i).2.symm
      let c₂ : Cell((groupSchemeActionProduct T.X (OnBase F)).X, (OnBase X).X;
          p.vcomp i.left, j.vcomp g₂) :=
        Bicategory.whiskerRightIso (trivialCoherentActionUnitCell T F) i.left ≪≫
          coherentActionMorphismCell Triv[T, F] A' α' i e vertical
      ∀ (_ : Stack.IsClosedImmersion i.left) (_ : Stack.IsClosedImmersion f)
        (_ : IsTwoCartesianWithCell i.left g₁ p j c₁) (_ : IsTwoCartesianWithCell i.left g₂ p j c₂)
        (_ : IsTwoCartesian g₁ (actFst (G := T.X) (OnBase X).toBase) (OnBase X).toBase
          (groupToBase (G := T.X)))
        (_ : IsTwoCartesian g₂ (actFst (G := T.X) (OnBase X).toBase) (OnBase X).toBase
          (groupToBase (G := T.X)))
        (_ : ∀ (U : Scheme.{u}) (s : StackInGroupoids.Hom (schemeStack U)
            (stackActionQuotient G X A).X), IsRepresentableWith (HoldsViaSome @Smooth) s →
          ∃ (U₁ : Scheme.{u}) (s₁ : StackInGroupoids.Hom (schemeStack U₁) (OnBase X).X)
            (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject s₁) ⟶
              schemePointObject s),
            IsRepresentableWith (HoldsViaSome @Smooth) s₁ ∧ Smooth (show U₁ ⟶ U from b.base) ∧
              Surjective (show U₁ ⟶ U from b.base))
        (M : DifferentialStackModules (OnBase F).X) (q : M ⟶ dmConormalModule i.left hX hF)
        (_ : Epi q) (N : StackFiniteLocallyFreeModule (stackActionQuotient G F Triv[G, F]).X)
        (δ : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t
            (stackFiniteLocallyFree_dual N))) ≅ M)
        (w : StackActionQuotientLabelledCellWitness G F T ε p p rfl
          (trivialDmStackGroupAction_smul_eq_proj T F).symm)
        (lin : (dmModulePullback p hF hGF).obj M ≅ (dmModulePullback p hF hGF).obj M)
        (_ : IsQuotientModuleLinearization t p p hF hGF (stackFiniteLocallyFree_dual N) M δ w.cell lin)
        (b₁ b₂ : (dmModulePullback p hF hGF).obj (dmConormalModule i.left hX hF) ⟶
          dmConormalModule j hGX hGF)
        (_ : IsDmConormalBaseChange hF hX hGF hGX i.left g₁ p j c₁ b₁)
        (_ : IsDmConormalBaseChange hF hX hGF hGX i.left g₂ p j c₂ b₂)
        (_ : (dmModulePullback p hF hGF).map q ≫ b₁ =
          lin.hom ≫ (dmModulePullback p hF hGF).map q ≫ b₂),
        ∃ Q : StackConormalSurjection f N,
          ConormalSurjectionLiesOver (i := i.left) (hF := hF) (hX := hX) t tX Q (OnBase X).toBase δ
            (q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left
              (OnBase X).toBase) := by
  intro A' α' t tX f p j g₁ g₂ e vertical c₁ c₂ closed closedQ hc₁ hc₂ sq₁ sq₂ lift M q hq N δ w lin hlin
    b₁ b₂ hb₁ hb₂ equivariant
  have hT : Smooth T.X.hom := by
    let eT : T.X ≅ G.X := (Grp.forget (Over S)).mapIso ε
    have : IsIso eT.hom.left := ((Over.forget S).mapIso eT).isIso_hom
    rw [← Over.w eT.hom]
    infer_instance
  obtain ⟨κ, m, hκ, hm, compat⟩ :=
    w.exists_equivariant_cells G F X T ε A α i hi e vertical
  exact exists_conormalSurjection_liesOver_of_equivariant closed closedQ (OnBase X).toBase κ hκ c₁ hc₁ c₂
    hc₂ w.cell m hm compat lift
    (fun U s hs => compositionRepresentableSmooth s tX hs
      (stackActionQuotientAtlasMap_isRepresentableWith_smooth G X A))
    (smooth_comp_of_isTwoCartesian sq₁ hT) (smooth_comp_of_isTwoCartesian sq₂ hT)
    (exists_chart_of_isTwoCartesian sq₁) N δ q hq lin hlin hb₁ hb₂ equivariant

end HodgeAtoms
