module

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd

public meta import HodgeAtoms.Blueprint.Attr

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem cast_map_aux {C : Type (u+1)} [Category.{u} C]
    {P Q : Cᵒᵖ ⥤ Type u} (e : P = Q) {a b : Cᵒᵖ} (f : a ⟶ b) (x : P.obj a) :
    cast (congrArg (fun R : Cᵒᵖ ⥤ Type u => R.obj b) e) (P.map f x) =
      Q.map f (cast (congrArg (fun R : Cᵒᵖ ⥤ Type u => R.obj a) e) x) := by
  cases e
  rfl

variable {k : Type u} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
variable (hM : IsSeparatedDMFiniteType M)
variable {r s : ℕ}
variable {E₁ : StackFiniteLocallyFreeModule M.X} {E₂ : StackFiniteLocallyFreeModule M.X}
variable {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁}
variable {V₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂}
variable {V₁₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s)
  (stackFiniteLocallyFree_biprod E₁ E₂)}

/-! The two projections of the total space of the biproduct module to the total spaces
of the factors, as morphisms of stacks over the base scheme. -/

/-- The underlying presheaf of abelian groups of the biproduct's section sheaf, mapped to
the underlying presheaf of abelian groups of the first factor's section sheaf. -/
private noncomputable def sectionProductFstPresheafMap :
    (stackFiniteLocallyFree_biprod E₁ E₂).carrier.val.presheaf ⟶
      E₁.carrier.val.presheaf :=
  ((SheafOfModules.toSheaf _).map (stackFiniteLocallyFree_biprod_fst E₁ E₂)).hom

/-- The underlying presheaf of abelian groups of the biproduct's section sheaf, mapped to
the underlying presheaf of abelian groups of the second factor's section sheaf. -/
private noncomputable def sectionProductSndPresheafMap :
    (stackFiniteLocallyFree_biprod E₁ E₂).carrier.val.presheaf ⟶
      E₂.carrier.val.presheaf :=
  ((SheafOfModules.toSheaf _).map (stackFiniteLocallyFree_biprod_snd E₁ E₂)).hom

/-- The section of the first factor over a point of the biproduct total space,
in the underlying presheaf form. -/
private noncomputable def sectionProductFstSectionPre
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck) :
    (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map
        (bundleProj hM.1 V₁₂).left).obj y)) :=
  (Functor.whiskerRight sectionProductFstPresheafMap
    (CategoryTheory.forget AddCommGrpCat)).app
    (Opposite.op ((Pseudofunctor.CoGrothendieck.map
      (bundleProj hM.1 V₁₂).left).obj y))
    (V₁₂.universal.1 (Opposite.op y))

/-- The section of the second factor over a point of the biproduct total space,
in the underlying presheaf form. -/
private noncomputable def sectionProductSndSectionPre
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck) :
    (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map
        (bundleProj hM.1 V₁₂).left).obj y)) :=
  (Functor.whiskerRight sectionProductSndPresheafMap
    (CategoryTheory.forget AddCommGrpCat)).app
    (Opposite.op ((Pseudofunctor.CoGrothendieck.map
      (bundleProj hM.1 V₁₂).left).obj y))
    (V₁₂.universal.1 (Opposite.op y))

/-- The section of the first factor over a point of the biproduct total space. -/
private noncomputable def sectionProductFstSection
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck) :
    ((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map
        (bundleProj hM.1 V₁₂).left).obj y)) :=
  Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y)))
    (bundleSectionSheaf_obj M.X E₁))
    (sectionProductFstSectionPre hM y)

/-- The section of the second factor over a point of the biproduct total space. -/
private noncomputable def sectionProductSndSection
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck) :
    ((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map
        (bundleProj hM.1 V₁₂).left).obj y)) :=
  Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
      (Opposite.op ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y)))
    (bundleSectionSheaf_obj M.X E₂))
    (sectionProductSndSectionPre hM y)

/-- Transport of a section value along an equality of presheaves. -/
private theorem sectionProduct_forget_cast_map
    {F G : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ ⥤ AddCommGrpCat}
    (hFG : F = G)
    {q q' : Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor} (k : q ⟶ q')
    (x : (G ⋙ CategoryTheory.forget AddCommGrpCat).obj (Opposite.op q')) :
    (F ⋙ CategoryTheory.forget AddCommGrpCat).map (Opposite.op k)
        (Eq.mpr (congrArg
          (fun F' => (F' ⋙ CategoryTheory.forget AddCommGrpCat).obj (Opposite.op q')) hFG) x) =
      Eq.mpr (congrArg
          (fun F' => (F' ⋙ CategoryTheory.forget AddCommGrpCat).obj (Opposite.op q)) hFG)
        ((G ⋙ CategoryTheory.forget AddCommGrpCat).map (Opposite.op k) x) := by
  subst hFG
  rfl

/-- Naturality of the underlying-presheaf section of the first factor. -/
private theorem sectionProductFstSectionPre_natural
    {y' y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    sectionProductFstSectionPre hM y' =
      (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).map f).op
        (sectionProductFstSectionPre hM y) := by
  let p := (bundleProj hM.1 V₁₂).left
  have huniv : ((stackFiniteLocallyFree_biprod E₁ E₂).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map p).map f).op
        (V₁₂.universal.1 (Opposite.op y)) = V₁₂.universal.1 (Opposite.op y') :=
    V₁₂.universal.2 (Opposite.op f)
  have hn := congrArg
    (fun h => (CategoryTheory.forget AddCommGrpCat).map h
      (V₁₂.universal.1 (Opposite.op y)))
    (NatTrans.naturality sectionProductFstPresheafMap
      ((Pseudofunctor.CoGrothendieck.map p).map f).op)
  show (CategoryTheory.forget AddCommGrpCat).map (sectionProductFstPresheafMap.app _)
        (V₁₂.universal.1 (Opposite.op y')) =
      (CategoryTheory.forget AddCommGrpCat).map
        ((E₁.carrier.val.presheaf).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op)
        ((CategoryTheory.forget AddCommGrpCat).map
          (sectionProductFstPresheafMap.app _) (V₁₂.universal.1 (Opposite.op y)))
  rw [← huniv]
  exact hn

/-- Naturality of the section of the first factor over a point of the biproduct
total space, along every arrow of the big site. -/
private theorem sectionProductFstSection_natural
    {y' y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    sectionProductFstSection hM y' =
      ((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).map f).op
        (sectionProductFstSection hM y) := by
  let p := (bundleProj hM.1 V₁₂).left
  show Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
      (bundleSectionSheaf_obj M.X E₁))
      (sectionProductFstSectionPre hM y') =
    ((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
      ((Pseudofunctor.CoGrothendieck.map p).map f).op
      (Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
      (bundleSectionSheaf_obj M.X E₁))
        (sectionProductFstSectionPre hM y))
  calc Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
        (bundleSectionSheaf_obj M.X E₁))
        (sectionProductFstSectionPre hM y')
      = Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
        (bundleSectionSheaf_obj M.X E₁))
        ((E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op
          (sectionProductFstSectionPre hM y)) :=
        congrArg _ (sectionProductFstSectionPre_natural hM f)
    _ = ((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op
          (Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
            (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
          (bundleSectionSheaf_obj M.X E₁))
            (sectionProductFstSectionPre hM y)) :=
        (sectionProduct_forget_cast_map (bundleSectionSheaf_obj M.X E₁)
          ((Pseudofunctor.CoGrothendieck.map p).map f)
          (sectionProductFstSectionPre hM y)).symm

/-- Naturality of the underlying-presheaf section of the second factor. -/
private theorem sectionProductSndSectionPre_natural
    {y' y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    sectionProductSndSectionPre hM y' =
      (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).map f).op
        (sectionProductSndSectionPre hM y) := by
  let p := (bundleProj hM.1 V₁₂).left
  have huniv : ((stackFiniteLocallyFree_biprod E₁ E₂).carrier.val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map p).map f).op
        (V₁₂.universal.1 (Opposite.op y)) = V₁₂.universal.1 (Opposite.op y') :=
    V₁₂.universal.2 (Opposite.op f)
  have hn := congrArg
    (fun h => (CategoryTheory.forget AddCommGrpCat).map h
      (V₁₂.universal.1 (Opposite.op y)))
    (NatTrans.naturality sectionProductSndPresheafMap
      ((Pseudofunctor.CoGrothendieck.map p).map f).op)
  show (CategoryTheory.forget AddCommGrpCat).map (sectionProductSndPresheafMap.app _)
        (V₁₂.universal.1 (Opposite.op y')) =
      (CategoryTheory.forget AddCommGrpCat).map
        ((E₂.carrier.val.presheaf).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op)
        ((CategoryTheory.forget AddCommGrpCat).map
          (sectionProductSndPresheafMap.app _) (V₁₂.universal.1 (Opposite.op y)))
  rw [← huniv]
  exact hn

/-- Naturality of the section of the second factor over a point of the biproduct
total space, along every arrow of the big site. -/
private theorem sectionProductSndSection_natural
    {y' y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y) :
    sectionProductSndSection hM y' =
      ((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).map f).op
        (sectionProductSndSection hM y) := by
  let p := (bundleProj hM.1 V₁₂).left
  show Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
      (bundleSectionSheaf_obj M.X E₂))
      (sectionProductSndSectionPre hM y') =
    ((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
      ((Pseudofunctor.CoGrothendieck.map p).map f).op
      (Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
      (bundleSectionSheaf_obj M.X E₂))
        (sectionProductSndSectionPre hM y))
  calc Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
        (bundleSectionSheaf_obj M.X E₂))
        (sectionProductSndSectionPre hM y')
      = Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
          (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y')))
        (bundleSectionSheaf_obj M.X E₂))
        ((E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op
          (sectionProductSndSectionPre hM y)) :=
        congrArg _ (sectionProductSndSectionPre_natural hM f)
    _ = ((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
          ((Pseudofunctor.CoGrothendieck.map p).map f).op
          (Eq.mpr (congrArg (fun F => (F ⋙ CategoryTheory.forget AddCommGrpCat).obj
            (Opposite.op ((Pseudofunctor.CoGrothendieck.map p).obj y)))
          (bundleSectionSheaf_obj M.X E₂))
            (sectionProductSndSectionPre hM y)) :=
        (sectionProduct_forget_cast_map (bundleSectionSheaf_obj M.X E₂)
          ((Pseudofunctor.CoGrothendieck.map p).map f)
          (sectionProductSndSectionPre hM y)).symm

/-- The first projection of the total space of the biproduct as a morphism over the base:
the underlying morphism of stacks built from the first projection of the biproduct module. -/
def sectionProductFst :
    StackOver.Hom (bundleTotalSpace hM.1 V₁₂) (bundleTotalSpace hM.1 V₁) :=
  CategoryTheory.Over.homMk
    (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁) (bundleProj hM.1 V₁₂).left
      (sectionProductFstSection hM) (fun f => sectionProductFstSection_natural hM f))
    (by
      have h1 : ((cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁)
          (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
          (fun f => sectionProductFstSection_natural hM f)).vcomp V₁.proj)
          = (bundleProj hM.1 V₁₂).left :=
        cartesianBundleSectionStack_lift_proj (bundleSectionSheaf M.X E₁)
          (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
          (fun f => sectionProductFstSection_natural hM f)
      show (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁)
          (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
          (fun f => sectionProductFstSection_natural hM f)).vcomp
            (bundleTotalSpace hM.1 V₁).toBase = (bundleTotalSpace hM.1 V₁₂).toBase
      rw [show (bundleTotalSpace hM.1 V₁).toBase = V₁.proj.vcomp M.toBase from rfl,
        ← strongTrans_vcomp_assoc, h1]
      rfl)

/-- The first projection of the biproduct total space is compatible with the projections to the
base: composing with the bundle projection recovers the projection of the biproduct total space. -/
theorem sectionProductFst_proj :
    (sectionProductFst hM).left.vcomp (bundleProj hM.1 V₁).left = (bundleProj hM.1 V₁₂).left :=
  cartesianBundleSectionStack_lift_proj _ _ _ _

/-- The second projection of the total space of the biproduct as a morphism over the base:
the underlying morphism of stacks built from the second projection of the biproduct module. -/
def sectionProductSnd :
    StackOver.Hom (bundleTotalSpace hM.1 V₁₂) (bundleTotalSpace hM.1 V₂) :=
  CategoryTheory.Over.homMk
    (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂) (bundleProj hM.1 V₁₂).left
      (sectionProductSndSection hM) (fun f => sectionProductSndSection_natural hM f))
    (by
      have h1 : ((cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂)
          (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
          (fun f => sectionProductSndSection_natural hM f)).vcomp V₂.proj)
          = (bundleProj hM.1 V₁₂).left :=
        cartesianBundleSectionStack_lift_proj (bundleSectionSheaf M.X E₂)
          (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
          (fun f => sectionProductSndSection_natural hM f)
      show (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂)
          (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
          (fun f => sectionProductSndSection_natural hM f)).vcomp
            (bundleTotalSpace hM.1 V₂).toBase = (bundleTotalSpace hM.1 V₁₂).toBase
      rw [show (bundleTotalSpace hM.1 V₂).toBase = V₂.proj.vcomp M.toBase from rfl,
        ← strongTrans_vcomp_assoc, h1]
      rfl)

/-- The second projection of the biproduct total space is compatible with the projections to the
base: composing with the bundle projection recovers the projection of the biproduct total space. -/
theorem sectionProductSnd_proj :
    (sectionProductSnd hM).left.vcomp (bundleProj hM.1 V₂).left = (bundleProj hM.1 V₁₂).left :=
  cartesianBundleSectionStack_lift_proj _ _ _ _


/-- The lift underlying `sectionProductFst`: the biproduct section projection as a strong
transformation into the first factor's section stack. -/
def sectionProductFstLift :
    V₁₂.total.toSchPseudofunctor ⟶ V₁.total.toSchPseudofunctor :=
  cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁) (bundleProj hM.1 V₁₂).left
    (sectionProductFstSection hM) (fun f => sectionProductFstSection_natural hM f)

private theorem sectionProductFst_left_eq_lift :
    (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left =
      sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM := rfl

/-- The underlying strong transformation of `sectionProductFst` is `sectionProductFstLift`. -/
theorem sectionProductFst_left_eq_lift_pub :
    (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left =
      sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM :=
  sectionProductFst_left_eq_lift hM

/-- The section of the first projection of the biproduct total stack, transported back to
the base of the biproduct total stack, is the first projection of the universal section of
`V₁₂`. -/
theorem sectionProductFstLift_sec_formula
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck)
    (h : (Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y =
      cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₁)
        (sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM) y) :
    (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
      (cast (congrArg (fun R => R.obj
          (Opposite.op (cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₁)
            (sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM) y)))
        (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
          (bundleSectionSheaf_obj M.X E₁)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₁)
          (sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM) y)) =
      (stackFiniteLocallyFree_biprod_fst E₁ E₂).val.app
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y))
        (V₁₂.universal.1 (Opposite.op y)) := by
  have hsec := cartesianBundleSectionStack_lift_sec (bundleSectionSheaf M.X E₁)
    (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
    (fun f => sectionProductFstSection_natural hM f) y
  change (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
    (cast (congrArg (fun R => R.obj
      (Opposite.op (cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₁)
        (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁)
          (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
          (fun f => sectionProductFstSection_natural hM f)) y)))
      (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
        (bundleSectionSheaf_obj M.X E₁)))
      (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₁)
        (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₁)
          (bundleProj hM.1 V₁₂).left (sectionProductFstSection hM)
          (fun f => sectionProductFstSection_natural hM f)) y)) = _
  dsimp only [sectionProductFstLift] at h
  rw [hsec]
  have cast_map₁ : ∀ {a b : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ}
      (f : a ⟶ b)
      (x : ((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj a),
      cast (congrArg (fun R : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ ⥤ Type u =>
          R.obj b)
          (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
            (bundleSectionSheaf_obj M.X E₁)))
          (((bundleSectionSheaf M.X E₁).obj ⋙ CategoryTheory.forget AddCommGrpCat).map f x) =
        (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f
          (cast (congrArg (fun R : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ ⥤ Type u =>
            R.obj a)
            (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
              (bundleSectionSheaf_obj M.X E₁))) x) := by
    intro a b f x
    exact cast_map_aux (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
      (bundleSectionSheaf_obj M.X E₁)) f x
  have cast_mpr : ∀ {α β : Type u} (e₁ e₂ : α = β) (x : β),
      cast e₁ (Eq.mpr e₂ x) = x := by
    intro α β e₁ e₂ x
    cases e₁
    cases e₂
    rfl
  erw [cast_map₁]
  simp only [sectionProductFstSection]
  erw [cast_mpr]
  have cancel_map : ∀ {a b : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)}
      (h : a = b) (h₀ : b = a)
      (x : (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op a)),
      (E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
        ((E₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h₀).op x) = x := by
    intro a b h h₀ x
    subst h
    cases h₀
    simp
    rfl
  erw [cancel_map]
  simp only [sectionProductFstSectionPre, sectionProductFstPresheafMap,
    Functor.whiskerRight_app, Functor.comp_map, SheafOfModules.toSheaf_map_hom]
  rfl

/-- The lift underlying `sectionProductSnd`: the biproduct section projection as a strong
transformation into the second factor's section stack. -/
def sectionProductSndLift :
    V₁₂.total.toSchPseudofunctor ⟶ V₂.total.toSchPseudofunctor :=
  cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂) (bundleProj hM.1 V₁₂).left
    (sectionProductSndSection hM) (fun f => sectionProductSndSection_natural hM f)

private theorem sectionProductSnd_left_eq_lift :
    (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left =
      sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM := rfl

/-- The underlying strong transformation of `sectionProductSnd` is `sectionProductSndLift`. -/
theorem sectionProductSnd_left_eq_lift_pub :
    (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left =
      sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM :=
  sectionProductSnd_left_eq_lift hM

/-- The section of the second projection of the biproduct total stack, transported back to
the base of the biproduct total stack, is the second projection of the universal section of
`V₁₂`. -/
theorem sectionProductSndLift_sec_formula
    (y : (bundleTotalSpace hM.1 V₁₂).toOver.left.toSchPseudofunctor.CoGrothendieck)
    (h : (Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y =
      cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₂)
        (sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM) y) :
    (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
      (cast (congrArg (fun R => R.obj
          (Opposite.op (cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₂)
            (sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM) y)))
        (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
          (bundleSectionSheaf_obj M.X E₂)))
        (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₂)
          (sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM) y)) =
      (stackFiniteLocallyFree_biprod_snd E₁ E₂).val.app
        (Opposite.op ((Pseudofunctor.CoGrothendieck.map (bundleProj hM.1 V₁₂).left).obj y))
        (V₁₂.universal.1 (Opposite.op y)) := by
  have hsec := cartesianBundleSectionStack_lift_sec (bundleSectionSheaf M.X E₂)
    (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
    (fun f => sectionProductSndSection_natural hM f) y
  change (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
    (cast (congrArg (fun R => R.obj
      (Opposite.op (cartesianBundleSectionStack_base (bundleSectionSheaf M.X E₂)
        (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂)
          (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
          (fun f => sectionProductSndSection_natural hM f)) y)))
      (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
        (bundleSectionSheaf_obj M.X E₂)))
      (cartesianBundleSectionStack_sec (bundleSectionSheaf M.X E₂)
        (cartesianBundleSectionStack_lift (bundleSectionSheaf M.X E₂)
          (bundleProj hM.1 V₁₂).left (sectionProductSndSection hM)
          (fun f => sectionProductSndSection_natural hM f)) y)) = _
  dsimp only [sectionProductSndLift] at h
  rw [hsec]
  have cast_map₁ : ∀ {a b : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ}
      (f : a ⟶ b)
      (x : ((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj a),
      cast (congrArg (fun R : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ ⥤ Type u =>
          R.obj b)
          (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
            (bundleSectionSheaf_obj M.X E₂)))
          (((bundleSectionSheaf M.X E₂).obj ⋙ CategoryTheory.forget AddCommGrpCat).map f x) =
        (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f
          (cast (congrArg (fun R : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)ᵒᵖ ⥤ Type u =>
            R.obj a)
            (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
              (bundleSectionSheaf_obj M.X E₂))) x) := by
    intro a b f x
    exact cast_map_aux (congrArg (fun P => P ⋙ CategoryTheory.forget AddCommGrpCat)
      (bundleSectionSheaf_obj M.X E₂)) f x
  have cast_mpr : ∀ {α β : Type u} (e₁ e₂ : α = β) (x : β),
      cast e₁ (Eq.mpr e₂ x) = x := by
    intro α β e₁ e₂ x
    cases e₁
    cases e₂
    rfl
  erw [cast_map₁]
  simp only [sectionProductSndSection]
  erw [cast_mpr]
  have cancel_map : ∀ {a b : (Pseudofunctor.CoGrothendieck M.X.toSchPseudofunctor)}
      (h : a = b) (h₀ : b = a)
      (x : (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op a)),
      (E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
        ((E₂.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h₀).op x) = x := by
    intro a b h h₀ x
    subst h
    cases h₀
    simp
    rfl
  erw [cancel_map]
  simp only [sectionProductSndSectionPre, sectionProductSndPresheafMap,
    Functor.whiskerRight_app, Functor.comp_map, SheafOfModules.toSheaf_map_hom]
  rfl


/-- The lift `sectionProductFstLift` does not depend on the chosen package for the first
factor: its definition only uses the projection of `V₁₂` and the two modules. -/
theorem sectionProductFstLift_irrel
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁) :
    sectionProductFstLift (V₁ := V₁) (V₁₂ := V₁₂) hM =
      sectionProductFstLift (V₁ := V₁') (V₁₂ := V₁₂) hM := by
  rfl

/-- The lift `sectionProductSndLift` does not depend on the chosen package for the second
factor: its definition only uses the projection of `V₁₂` and the two modules. -/
theorem sectionProductSndLift_irrel
    (V₂' : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂) :
    sectionProductSndLift (V₂ := V₂) (V₁₂ := V₁₂) hM =
      sectionProductSndLift (V₂ := V₂') (V₁₂ := V₁₂) hM := by
  rfl

end HodgeAtoms.Stack


