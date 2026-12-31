module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition_continuous
import HodgeAtoms.Nodes.Concepts.smooth_atlas_chart_postcomposition_cocontinuous
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import TauCeti.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.CoverLifting
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

universe u

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth


/-- Smooth chart restriction is exact and is induced by postcomposition on charts and
the canonical comparison of structure sheaves. -/
@[blueprint "smooth_atlas_module_restriction"]
theorem smoothAtlasModuleRestriction {X Q : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Q) (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hX : IsDeligneMumford X) :
    let J := etaleTopology X.toSchPseudofunctor
    let K := chartEtaleTopology Q.toSchPseudofunctor @Smooth
    let R := chartStructureSheaf Q.toSchPseudofunctor @Smooth
    ∃ F : SheafOfModules.{u + 1} R ⥤ DifferentialStackModules X,
      F.Additive ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      ∃ (c : Small X ⥤ Lisse Q) (hc : c.IsContinuous J K)
        (hobj : ∀ U, c.obj U = ⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩),
        letI := hc
        (∀ (U V : Small X) (f : U ⟶ V),
          c.map f ≍ (show
            (⟨U.V, U.v.vcomp p, smoothStackEtaleChartComp p hp U⟩ : Lisse Q) ⟶
              ⟨V.V, V.v.vcomp p, smoothStackEtaleChartComp p hp V⟩ from
            let m := HodgeAtoms.Stack.ofPresheafHom f.φ.hom
            ⟨f.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f.iso p ≪≫
              Bicategory.associator (B := SchPseudofunctor.{u}) m V.v p⟩)) ∧
        ∃ η : structureSheaf X.toSchPseudofunctor ⟶
            (c.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R,
          IsIso η ∧ F = SheafOfModules.pushforward.{u + 1}
            ((structureSheafComparison X).hom ≫ η) ∧
          ∀ U : (Small X)ᵒᵖ,
            (toSheafify J (structurePresheaf X.toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat)).app U ≫ η.hom.app U =
              eqToHom (congrArg (fun V : Lisse Q =>
                (structurePresheaf Q.toSchPseudofunctor @Smooth ⋙
                  forget₂ CommRingCat RingCat).obj (Opposite.op V)) (hobj U.unop).symm) ≫
              (toSheafify K (structurePresheaf Q.toSchPseudofunctor @Smooth ⋙
                forget₂ CommRingCat RingCat)).app (c.op.obj U) := by
  intro J K R
  -- The chart functor is postcomposition with `p`; it is continuous and cocontinuous.
  let c := smoothAtlasChartPostcomp p (smoothStackEtaleChartComp p hp)
  let hc : c.IsContinuous J K := smoothAtlasChartPostcomp_isContinuous p _
  have : c.IsCocontinuous J K := smoothAtlasChartPostcomp_isCocontinuous p _
  -- Restriction along a continuous and cocontinuous functor commutes with sheafification;
  -- `η` is the resulting comparison of structure sheaves.
  let P := structurePresheaf Q.toSchPseudofunctor @Smooth ⋙ forget₂ CommRingCat RingCat
  let e := c.sheafPushforwardContinuousPresheafToSheafIso J K P
  let η : structureSheaf X.toSchPseudofunctor ⟶
      (c.sheafPushforwardContinuous RingCat.{u + 1} J K).obj R := e.inv
  have : IsIso η := inferInstanceAs (IsIso e.inv)
  let φ := (structureSheafComparison X).hom ≫ η
  let F := SheafOfModules.pushforward.{u + 1} φ
  -- On underlying abelian sheaves, `F` is restriction of sheaves along `c`.
  let S := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let A := c.sheafPushforwardContinuous AddCommGrpCat.{u + 1} J K
  let iso : F ⋙ SheafOfModules.toSheaf.{u + 1} S ≅
      SheafOfModules.toSheaf.{u + 1} R ⋙ A := Iso.refl _
  have : ReflectsFiniteLimits (SheafOfModules.toSheaf.{u + 1} S) :=
    reflectsFiniteLimits_of_reflectsIsomorphisms _
  have hlim : PreservesFiniteLimits F := by
    have : PreservesFiniteLimits (F ⋙ SheafOfModules.toSheaf.{u + 1} S) :=
      preservesFiniteLimits_of_natIso iso.symm
    exact preservesFiniteLimits_of_reflects_of_preserves F (SheafOfModules.toSheaf.{u + 1} S)
  have hA : PreservesFiniteColimits A := by
    have : A.PreservesEpimorphisms :=
      CategoryTheory.Functor.preservesEpimorphisms_sheafPushforwardContinuous c AddCommGrpCat.{u + 1} J K
    have : A.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels A
    exact A.preservesFiniteColimits_of_preservesHomology
  have hcolim : PreservesFiniteColimits F := by
    have h1 : HasFiniteColimits (SheafOfModules.{u + 1} S) := inferInstance
    have h2 : PreservesFiniteColimits (SheafOfModules.toSheaf.{u + 1} S) := inferInstance
    have h3 : (SheafOfModules.toSheaf.{u + 1} S).ReflectsIsomorphisms := inferInstance
    have : PreservesFiniteColimits (F ⋙ SheafOfModules.toSheaf.{u + 1} S) :=
      preservesFiniteColimits_of_natIso iso.symm
    exact preservesFiniteColimits_of_reflects_of_preserves F (SheafOfModules.toSheaf.{u + 1} S)
  refine ⟨F, inferInstance, hlim, hcolim, c, hc, fun U => rfl, fun U V f => HEq.rfl, η,
    inferInstance, rfl, fun U => ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  exact NatTrans.congr_app
    (c.toSheafify_sheafPushforwardContinuousPresheafToSheafIso_inv_hom J K P) U




end HodgeAtoms.Stack
