module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_presentation_map_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.total_pullback_composition_left_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport_augmentation

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Point data of a Čech square transports along compatible invertible 2-cells on
the two horizontal morphisms. -/
theorem relativeCechSquareHasPoints_whiskerLeft
    {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {hf : IsRepresentableWith (fun _ _ _ => True) f}
    {hf' : IsRepresentableWith (fun _ _ _ => True) f'}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h₁' h₂' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {comm₁ : h₁' ≫ f ≅ f' ≫ h₁}
    {comm₂ : h₂' ≫ f ≅ f' ≫ h₂}
    (α : h₁' ≅ h₂') (β : h₁ ≅ h₂)
    (hcomm : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ comm₂ =
      comm₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    {a : SmoothAtlas S.toSchPseudofunctor}
    {a' : SmoothAtlas S'.toSchPseudofunctor}
    {b : a'.U ⟶ a.U}
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h₁)
    {p : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f' a'.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))}
    {q : (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S'.toSchPseudofunctor) a'.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).2.2)) ⟶
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S.toSchPseudofunctor) a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2))}
    (v : relativeCechSquareHasPoints hS hS' f f' hf hf' h₁ h₁' comm₁ a a' b e p q) :
    relativeCechSquareHasPoints hS hS' f f' hf hf' h₂ h₂' comm₂ a a' b
      (e ≪≫ Bicategory.whiskerLeftIso a'.map β) p q := by
  rw [relativeCechSquareHasPoints_iff]
  intro n W
  obtain ⟨hasLeft, hasRight⟩ := (relativeCechSquareHasPoints_iff.mp v n W)
  let targetCell₁ := (Bicategory.rightUnitor h₁).trans
    (Bicategory.leftUnitor h₁).symm
  let targetCell₂ := (Bicategory.rightUnitor h₂).trans
    (Bicategory.leftUnitor h₂).symm
  have targetHcomm :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β (𝟙 S.toSchPseudofunctor) ≪≫
          targetCell₂ =
        targetCell₁ ≪≫ Bicategory.whiskerLeftIso
          (B := SchPseudofunctor.{u}) (𝟙 S'.toSchPseudofunctor) β := by
    apply Iso.ext
    exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality β.hom
  constructor
  · intro x
    exact ⟨(hasLeft x).some ≪≫ (relativeCechSquarePoint_whiskerLeft.{u + 1, u, u, u + 1}
      (C := Scheme.{u})
      (comm := comm₁) (comm₂ := comm₂) (e := e)
      (α := α) (β := β) hcomm _ _ _).some⟩
  · intro x
    let B' := (relativeCechAlgebraicSpaceModels hS' (𝟙 S'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') a' n).2.2
    let x₀ : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 S'.toSchPseudofunctor) a'.map).obj ⟨W⟩ :=
      (B'.inv.app ⟨W⟩).toFunctor.obj ⟨⟨x⟩⟩
    exact ⟨(hasRight x).some ≪≫ (relativeCechSquarePoint_whiskerLeft.{u + 1, u, u, u + 1}
      (C := Scheme.{u}) (F := S.toSchPseudofunctor) (G := S.toSchPseudofunctor)
      (F' := S'.toSchPseudofunctor) (G' := S'.toSchPseudofunctor)
      (H := (schemeStack a.U).toSchPseudofunctor)
      (H' := (schemeStack a'.U).toSchPseudofunctor)
      (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 S'.toSchPseudofunctor)
      (h := h₁) (h' := h₁) (h₂ := h₂) (h₂' := h₂)
      (t := a.map) (t' := a'.map)
      (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))
      (comm := targetCell₁) (comm₂ := targetCell₂) (e := e)
      (α := β) (β := β) targetHcomm
      (Fin (n.unop.len + 1)) ⟨W⟩ x₀).some⟩

/-- Transporting a presentation map along compatible invertible 2-cells does not
change its Čech source map on the source presentations. -/
theorem relativeCechSquareSourceMap_transport
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hX' : IsAlgebraicStack X')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    relativeCechSquareSourceMap hX hX'
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X')
        g₁ g₁
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm)
        A.source A'.source P.sourceMap P.sourceComm =
      relativeCechSquareSourceMap hX hX'
        (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X')
        g₂ g₂
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm)
        A.source A'.source (P.transport α β e₂ hcompat).sourceMap
          (P.transport α β e₂ hcompat).sourceComm := by
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdX' := stackIdentity_isRepresentable X'
  let cellX₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
  let cellX₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
  obtain ⟨_, v₁⟩ := relativeCechSquareSourceMap_hasPoints
    hX hX' idX idX' hIdX hIdX'
    g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm
  obtain ⟨_, v₂⟩ := relativeCechSquareSourceMap_hasPoints
    hX hX' idX idX' hIdX hIdX'
    g₂ g₂ cellX₂ A.source A'.source P.sourceMap
    (P.sourceComm ≪≫ Bicategory.whiskerLeftIso A'.source.map α)
  have hcomm : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α idX ≪≫ cellX₂ =
      cellX₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) idX' α := by
    apply Iso.ext
    exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality α.hom
  have v₁' := relativeCechSquareHasPoints_whiskerLeft
    (hS := hX) (hS' := hX')
    (α := α) (β := α) (hcomm := hcomm) (e := P.sourceComm) v₁
  have hpManual := (relativeCechSquareHasPoints_unique
    hX hX' idX idX' hIdX hIdX'
    g₂ g₂ cellX₂ A.source A'.source P.sourceMap
    (P.sourceComm ≪≫ Bicategory.whiskerLeftIso A'.source.map α) v₁' v₂).1
  let sourcePairMap (z : Σ k : A'.source.U ⟶ A.source.U,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ A.source.map ≅
        A'.source.map ≫ g₂) :=
    relativeCechSquareSourceMap hX hX'
      idX idX' hIdX hIdX' g₂ g₂ cellX₂ A.source A'.source z.1 z.2
  have hpTransport := congrArg sourcePairMap
    (transport_sourcePair P α β e₂ hcompat)
  calc
    relativeCechSquareSourceMap hX hX'
        idX idX' hIdX hIdX' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm =
      relativeCechSquareSourceMap hX hX'
        idX idX' hIdX hIdX' g₂ g₂ cellX₂ A.source A'.source P.sourceMap
          (P.sourceComm ≪≫ Bicategory.whiskerLeftIso A'.source.map α) := hpManual
    _ = relativeCechSquareSourceMap hX hX'
        idX idX' hIdX hIdX' g₂ g₂ cellX₂ A.source A'.source
          (P.transport α β e₂ hcompat).sourceMap (P.transport α β e₂ hcompat).sourceComm :=
      hpTransport.symm

/-- Transporting a presentation map along compatible invertible 2-cells does not
change its Čech source map on the base presentations. -/
theorem relativeCechSquareBaseMap_transport
    {X S X' S' : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    relativeCechSquareSourceMap hS hS'
        (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S')
        h₁ h₁
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm)
        A.base A'.base P.baseMap P.baseComm =
      relativeCechSquareSourceMap hS hS'
        (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S')
        h₂ h₂
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm)
        A.base A'.base (P.transport α β e₂ hcompat).baseMap
          (P.transport α β e₂ hcompat).baseComm := by
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cellS₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm
  let cellS₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm
  let baseComm₂ : HodgeAtoms.Stack.ofPresheafHom (yoneda.map P.baseMap) ≫ A.base.map ≅
      A'.base.map ≫ h₂ :=
    P.baseComm ≪≫ Bicategory.whiskerLeftIso A'.base.map β
  obtain ⟨_, v₁⟩ := relativeCechSquareSourceMap_hasPoints
    hS hS' idS idS' hIdS hIdS' h₁ h₁ cellS₁ A.base A'.base
    P.baseMap P.baseComm
  obtain ⟨_, v₂⟩ := relativeCechSquareSourceMap_hasPoints
    hS hS' idS idS' hIdS hIdS' h₂ h₂ cellS₂ A.base A'.base
    P.baseMap baseComm₂
  have hcomm : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) β idS ≪≫ cellS₂ =
      cellS₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) idS' β := by
    apply Iso.ext
    exact CategoryTheory.Bicategory.rightUnitor_trans_leftUnitor_symm_naturality β.hom
  have v₁' := relativeCechSquareHasPoints_whiskerLeft
    (hS := hS) (hS' := hS') (α := β) (β := β)
    (hcomm := hcomm) (e := P.baseComm) v₁
  have hqManual := (relativeCechSquareHasPoints_unique
    hS hS' idS idS' hIdS hIdS' h₂ h₂ cellS₂ A.base A'.base P.baseMap
    baseComm₂ v₁' v₂).1
  let basePairMap (z : Σ k : A'.base.U ⟶ A.base.U,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ A.base.map ≅
        A'.base.map ≫ h₂) :=
    relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
      h₂ h₂ cellS₂ A.base A'.base z.1 z.2
  have hqTransport := congrArg basePairMap
    (transport_basePair P α β e₂ hcompat)
  calc
    relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
        h₁ h₁ cellS₁ A.base A'.base P.baseMap P.baseComm =
      relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
        h₂ h₂ cellS₂ A.base A'.base P.baseMap baseComm₂ := hqManual
    _ = relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
        h₂ h₂ cellS₂ A.base A'.base
        (P.transport α β e₂ hcompat).baseMap (P.transport α β e₂ hcompat).baseComm :=
      hqTransport.symm

private theorem ringedToposCotangentDescendedMap_whiskerRight_trans
    {C C' D D' E E' : Type (u + 1)}
    [SmallCategory C] [SmallCategory C'] [SmallCategory D] [SmallCategory D']
    [SmallCategory E] [SmallCategory E']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {K : GrothendieckTopology D} {K' : GrothendieckTopology D'}
    {M : GrothendieckTopology E} {M' : GrothendieckTopology E'}
    {R : Sheaf J CommRingCat.{u + 1}} {R' : Sheaf J' CommRingCat.{u + 1}}
    {B : Sheaf K CommRingCat.{u + 1}} {B' : Sheaf K' CommRingCat.{u + 1}}
    {T : Sheaf M CommRingCat.{u + 1}} {T' : Sheaf M' CommRingCat.{u + 1}}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (ε : CategoryTheory.Sheaf.RingedToposMorphism R B)
    (ε' : CategoryTheory.Sheaf.RingedToposMorphism R' B')
    (η₁ η₂ : CategoryTheory.Sheaf.RingedToposMorphism R R')
    (p : CategoryTheory.Sheaf.RingedToposMorphism B B')
    (q : CategoryTheory.Sheaf.RingedToposMorphism T T')
    (F : CategoryTheory.Sheaf.RingedToposMorphism T B)
    (F' : CategoryTheory.Sheaf.RingedToposMorphism T' B')
    [(CategoryTheory.Sheaf.modulePullback R R' η₁).Additive]
    [Functor.HasLeftDerivedFunctor
      ((CategoryTheory.Sheaf.modulePullback R R' η₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(CategoryTheory.Sheaf.modulePullback R R' η₂).Additive]
    [Functor.HasLeftDerivedFunctor
      ((CategoryTheory.Sheaf.modulePullback R R' η₂).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    (e : CategoryTheory.Sheaf.RingedToposMorphism.Iso (ε.comp p) (η₁.comp ε'))
    (a : CategoryTheory.Sheaf.RingedToposMorphism.Iso η₁ η₂)
    (c : CategoryTheory.Sheaf.RingedToposMorphism.Iso (η₁.comp ε') (η₂.comp ε'))
    (hc : c.toGeometricIso.alpha =
      Functor.isoWhiskerRight a.toGeometricIso.alpha ε'.geometric.L)
    (d : CategoryTheory.Sheaf.RingedToposMorphism.Iso (F.comp p) (q.comp F')) :
    ringedToposCotangentDescendedMap ε ε' η₂ p q F F' (e.trans c) d =
      (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} a).inv.app
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u + 1} F)) ≫
        ringedToposCotangentDescendedMap ε ε' η₁ p q F F' e d := by
  have hε' := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 ε'
  have hη₁ε' := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (η₁.comp ε')
  have hη₂ε' := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (η₂.comp ε')
  letI := hε'.choose
  letI := hε'.choose_spec
  letI := hη₁ε'.choose
  letI := hη₁ε'.choose_spec
  letI := hη₂ε'.choose
  letI := hη₂ε'.choose_spec
  unfold ringedToposCotangentDescendedMap
  dsimp only
  refine Eq.trans (congrArg _ ?_) (Adjunction.homEquiv_naturality_left
    (adj := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction R' B' ε').derivedAdj)
    (f := (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} a).inv.app
      ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u + 1} F))) (g := _))
  rw [ringedToposDerivedPullbackSquareIso_trans]
  simp only [ringedToposDerivedPullbackSquareIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc]
  have hLN := CategoryTheory.Sheaf.totalPullbackCompositionComparison_left_naturality
    ε' (e := a) (e' := c) hc
  have key : (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1}
        η₂ ε').symm ≪≫
      (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} c).symm ≪≫
      CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1} η₁ ε' =
    (Functor.isoWhiskerRight (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{u + 1} a) (CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ ε')).symm := by
    have h3 := congrArg (fun i => (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{u + 1} η₁ ε').symm ≪≫ i) hLN
    simp [Iso.trans_assoc] at h3
    have h4 := congrArg Iso.symm h3
    simp [Iso.trans_assoc] at h4
    exact h4
  have happ := congrArg (fun i => i.hom.app
    ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u + 1} F))) key
  simp [Category.assoc] at happ
  refine Eq.trans (congrArg (· ≫ _) happ) ?_
  rfl

private theorem cotangentMap_eq_descended_generalized
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hId := stackIdentity_isRepresentable X
    let hId' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cell : g ≫ idX ≅ idX' ≫ g :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS : h ≫ idS ≅ idS' ≫ h :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let d := (relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hIdS hId f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)
    let d' := (relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX' hIdS' hId' f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm) A'.base A'.source A'.chartMap A'.chartComm)
    let ε := (relativeCotangentAugmentation hX.isAlgebraicStack idX hId A.source hX)
    let ε' := (relativeCotangentAugmentation hX'.isAlgebraicStack idX' hId' A'.source hX')
    let η := (inducedEtaleRingedToposMorphism g hX hX')
    ∀ (pTot : _) (qTot : _) (hp : p = pTot) (hq : q = qTot)
    (Hgen :
        (∃ (w : pTot ≫ d = d' ≫ qTot)
            (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed pTot))
              ((Ringed qTot).comp (Ringed d'))),
            δ.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
              (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d pTot) (Type (u + 1)) _
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.topology _)
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pTot).1
              (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (pTot ≫ d)).1 ≪≫
              eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
              (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
                (SimplicialSpaceEtaleSite.pullbackFunctorCompIso qTot d') (Type (u + 1)) _
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.topology _)
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qTot).1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
                (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ qTot)).1).symm) ∧
          ∃ (qAux : strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
                (𝟙 X'.toSchPseudofunctor) A'.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hId' A'.source n).2.2) ⟶
              strictifyRepresentedDiagram
              (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
                (𝟙 X.toSchPseudofunctor) A.source.map)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.1)
              (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hId A.source n).2.2))
            (points : relativeCechSquareHasPoints hX.isAlgebraicStack hX'.isAlgebraicStack
              idX idX' hId hId' g g cell A.source A'.source P.sourceMap P.sourceComm pTot qAux)
            (cmp : Sheaf.RingedToposMorphism.Iso (ε.comp (Ringed pTot)) (η.comp ε')),
            relativeCechSquareAugmentationOnRepresentables hX hX'
              hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hId hId' g g cell
              A.source A'.source P.sourceMap P.sourceComm (p := pTot) (q := qAux) points cmp
    ),
    let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source))
    let M₁ := SheafOfModules.{u + 1} R₁
    letI := derivedSheafLocallySmall R₁
    letI : HasDerivedCategory.{u + 1} M₁ :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
    let R₂ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X' hX'.isAlgebraicStack A'.source))
    let M₂ := SheafOfModules.{u + 1} R₂
    letI := derivedSheafLocallySmall R₂
    letI : HasDerivedCategory.{u + 1} M₂ :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
    P.cotangentMap hX hX' hS hS' =
      ringedToposCotangentDescendedMap ε ε' η (Ringed pTot) (Ringed qTot)
        (Ringed d) (Ringed d') Hgen.2.choose_spec.choose_spec.choose
        Hgen.1.choose_spec.choose := by
  dsimp only
  intro pTot qTot hp hq Hgen
  cases hp
  cases hq
  rw [cotangentMap_def]

/-- Transporting a presentation map along invertible 2-cells changes its cotangent
comparison by precomposition with the inverse derived-pullback comparison of the
source 2-cell. -/
@[blueprint "relative_dm_cotangent_chart_map_transport"]
theorem cotangentMap_transport
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : StackIso X' S (g₁.vcomp f) (f'.vcomp h₁)}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A A' g₁ h₁ e₁)
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (e₂ : StackIso X' S (g₂.vcomp f) (f'.vcomp h₂))
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    (P.transport α β e₂ hcompat).cotangentMap hX hX' hS hS' =
      (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        P.cotangentMap hX hX' hS hS' := by
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdX' := stackIdentity_isRepresentable X'
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cellX₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₁).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₁).symm
  let cellX₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g₂).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g₂).symm
  let cellS₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₁).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₁).symm
  let cellS₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h₂).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h₂).symm
  let P₂ := P.transport α β e₂ hcompat
  have hpRaw :
      relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hIdX hIdX' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm =
      relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
        idX idX' hIdX hIdX' g₂ g₂ cellX₂ A.source A'.source P₂.sourceMap P₂.sourceComm := by
    exact relativeCechSquareSourceMap_transport hX.isAlgebraicStack hX'.isAlgebraicStack
      P α β e₂ hcompat
  have hqRaw :
      relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
        h₁ h₁ cellS₁ A.base A'.base P.baseMap P.baseComm =
      relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
        h₂ h₂ cellS₂ A.base A'.base P₂.baseMap P₂.baseComm := by
    exact relativeCechSquareBaseMap_transport hS hS' P α β e₂ hcompat
  let H₁ := P.totalSquares hX hX' hS hS'
  let H₂ := P₂.totalSquares hX hX' hS hS'
  clear_value H₁ H₂
  dsimp only at H₁ H₂
  generalize hp₁Gen : relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g₁ g₁ cellX₁ A.source A'.source P.sourceMap P.sourceComm = p₁Total at H₁
  generalize hq₁Gen : relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
      h₁ h₁ cellS₁ A.base A'.base P.baseMap P.baseComm = q₁Total at H₁
  generalize hp₂Gen : relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g₂ g₂ cellX₂ A.source A'.source P₂.sourceMap P₂.sourceComm = p₂Total at H₂
  generalize hq₂Gen : relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS'
      h₂ h₂ cellS₂ A.base A'.base P₂.baseMap P₂.baseComm = q₂Total at H₂
  have hpTotal : p₁Total = p₂Total :=
    hp₁Gen.symm.trans (hpRaw.trans hp₂Gen)
  have hqTotal : q₁Total = q₂Total :=
    hq₁Gen.symm.trans (hqRaw.trans hq₂Gen)
  let η₁ := inducedEtaleRingedToposMorphism g₁ hX hX'
  let η₂ := inducedEtaleRingedToposMorphism g₂ hX hX'
  let a := etaleRingedToposTwoCellIso hX hX' α
  let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
  let cSpec := (CategoryTheory.Sheaf.modulePullback_coherence.2.2.2.2 η₁ η₂ ε' ε').1 a
  let c := cSpec.choose
  have hc := cSpec.choose_spec
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
  let χ₁ := H₁.1.choose_spec.choose
  let χ₂ := H₂.1.choose_spec.choose
  have hχ : HEq χ₂ χ₁ := by
    cases hpTotal
    cases hqTotal
    have hSquares : H₁.1 = H₂.1 := Subsingleton.elim _ _
    have hChosen : χ₁ = χ₂ := congrArg (fun h => h.choose_spec.choose) hSquares
    cases hChosen
    rfl
  let eAug₁ := H₁.2.choose_spec.choose_spec.choose
  let eAug₂ := H₂.2.choose_spec.choose_spec.choose
  let eAugComp : CategoryTheory.Sheaf.RingedToposMorphism.Iso
      (ε.comp (Ringed p₁Total)) (η₂.comp ε') := eAug₁.trans c
  have hAug : HEq eAug₂ eAugComp := by
    have hSpecComp := augmentationOnRepresentables_transport hX hX' hS hS' P α β e₂ hcompat
      (p₁ := p₁Total) (p₂ := p₂Total)
      (q₁ := H₁.2.choose) (q₂ := H₂.2.choose)
      hpTotal H₂.2.choose_spec.choose eAug₁ c hc.1 H₁.2.choose_spec.choose
      H₁.2.choose_spec.choose_spec.choose_spec
    have hSpec₂ := H₂.2.choose_spec.choose_spec.choose_spec
    have heq := relativeCechSquareAugmentationOnRepresentables_unique hX hX'
      hX.isAlgebraicStack hX'.isAlgebraicStack idX idX' hIdX hIdX'
      g₂ g₂ cellX₂ A.source A'.source P₂.sourceMap P₂.sourceComm
      H₂.2.choose_spec.choose hSpec₂ hSpecComp
    cases hpTotal
    exact heq_of_eq heq
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX hIdS hIdX
    f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX' hIdS' hIdX'
    f' f' ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
    A'.base A'.source A'.chartMap A'.chartComm
  let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X' hX'.isAlgebraicStack A'.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  letI := derivedSheafLocallySmall R₂
  letI : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let p₁Ringed := Ringed p₁Total
  let p₂Ringed := Ringed p₂Total
  let q₁Ringed := Ringed q₁Total
  let q₂Ringed := Ringed q₂Total
  let dRinged := Ringed d
  let d'Ringed := Ringed d'
  have hDesc :
      ringedToposCotangentDescendedMap ε ε' η₂ p₂Ringed q₂Ringed
        dRinged d'Ringed eAug₂ χ₂ =
      (dmEtaleDerivedTwoMorphism hX hX' α).inv.app
          (A.cotangentObject hX hS) ≫
        ringedToposCotangentDescendedMap ε ε' η₁ p₁Ringed q₁Ringed
          dRinged d'Ringed eAug₁ χ₁ := by
    cases hpTotal
    cases hqTotal
    rw [eq_of_heq hχ, eq_of_heq hAug, dmEtaleDerivedTwoMorphism_eq]
    have hη₁ := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 η₁
    have hη₂ := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_coherence.{u + 1}.2.1 η₂
    letI := hη₁.choose
    letI := hη₁.choose_spec
    letI := hη₂.choose
    letI := hη₂.choose_spec
    exact ringedToposCotangentDescendedMap_whiskerRight_trans ε ε' η₁ η₂ p₂Ringed
      q₂Ringed dRinged d'Ringed eAug₁ a c hc.1 χ₁
  have hc₂ := cotangentMap_eq_descended_generalized hX hX' hS hS' (P.transport α β e₂ hcompat)
    p₂Total q₂Total hp₂Gen hq₂Gen H₂
  have hc₁ := cotangentMap_eq_descended_generalized hX hX' hS hS' P
    p₁Total q₁Total hp₁Gen hq₁Gen H₁
  rw [hc₂, hc₁]
  exact hDesc

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
