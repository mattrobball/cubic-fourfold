module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_two_term_restriction_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Double
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ModuleLiftOverPullback
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
public import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.IntoAKInjectiveComplexOpenNaturality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.CategoryTheory.Sites.Over.Abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.total_pullback_double_of_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_double_to_abelian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_double_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public section

open CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w w' w₁

/-- Suppose the restriction to a slice of a derived module object is the derived pullback of a
two-term finite locally free complex, and the pullback of its differential is isomorphic to the
restriction of a map `d` along an isomorphism of slice objects. Then the restriction of any
abelian-sheaf representative to the other slice is the two-term complex of `d`. -/
theorem overPullback_double_of_pullback_presentation
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    {Q Y : D} (γ : Q ≅ Y)
    [(K.over Q).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify (K.over Q) AddCommGrpCat.{u}]
    [(K.over Q).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    [instQ : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over Q))]
    [HasDerivedCategory.{w₁} (Sheaf K AddCommGrpCat.{u})]
    [(SheafOfModules.overFunctor.{u} (ringCatSheaf T) Q).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Q)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Q)]
    (v : Sheaf.RingedToposMorphism R (T.over Q))
    {A : Type w} [Category.{w'} A] [Preadditive A]
    (G : A ⥤ SheafOfModules.{u} (ringCatSheaf R)) [hG : G.Additive]
    (Kc : CochainComplex A ℤ) (hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (Kc.X i))
    (hflf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (G.obj (Kc.X i)))
    {A₀ A₁ : A} (φ : A₀ ⟶ A₁) (e₀ : A₀ ≅ Kc.X 0) (e₁ : A₁ ≅ Kc.X 1)
    (hd : φ = e₀.hom ≫ Kc.d 0 1 ≫ e₁.inv)
    {N₀ N₁ : SheafOfModules.{u} ((ringCatSheaf T).over Y)} (d : N₀ ⟶ N₁)
    (a₀ : (Sheaf.modulePullback R (T.over Q) v).obj (G.obj A₀) ≅
      (SheafOfModules.overMap (ringCatSheaf T) γ.hom).obj N₀)
    (a₁ : (Sheaf.modulePullback R (T.over Q) v).obj (G.obj A₁) ≅
      (SheafOfModules.overMap (ringCatSheaf T) γ.hom).obj N₁)
    (hn : (Sheaf.modulePullback R (T.over Q) v).map (G.map φ) ≫ a₁.hom =
      a₀.hom ≫ (SheafOfModules.overMap (ringCatSheaf T) γ.hom).map d)
    (Z : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T)))
    (Z' : DerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R)))
    (hZ : letI : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over Q))) := instQ
      Nonempty ((SheafOfModules.overFunctor.{u} (ringCatSheaf T) Q).mapDerivedCategory.obj Z ≅
        (Sheaf.ringedToposTotalLeftPullback R (T.over Q) v).obj Z'))
    (hZ' : Nonempty (Z' ≅
      DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc)))
    (Krep : CochainComplex (Sheaf K AddCommGrpCat.{u}) ℤ)
    (hKrep : Nonempty (DerivedCategory.Q.obj Krep ≅
      (SheafOfModules.toSheaf (ringCatSheaf T)).mapDerivedCategory.obj Z)) :
    Nonempty ((@DerivedCategory.Q (Sheaf (K.over Y) AddCommGrpCat.{u}) _ _
          (HasDerivedCategory.standard _)).obj
        (((K.overPullback AddCommGrpCat.{u} Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          Krep) ≅
      (@DerivedCategory.Q (Sheaf (K.over Y) AddCommGrpCat.{u}) _ _
          (HasDerivedCategory.standard _)).obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((SheafOfModules.toSheaf ((ringCatSheaf T).over Y)).map d) (by decide))) := by
  let instQ' : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over Q))) := instQ
  obtain ⟨hZ⟩ := hZ
  obtain ⟨hZ'⟩ := hZ'
  obtain ⟨hKrep⟩ := hKrep
  obtain ⟨p⟩ := nonempty_totalLeftPullback_iso_double_of_support R (T.over Q) v G Kc hz hflf
    φ e₀ e₁ hd ((SheafOfModules.overMap (ringCatSheaf T) γ.hom).map d) a₀ a₁ hn
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf T) Y).1.1
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf T) Y).1.2
  have : (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Y).Additive :=
    { map_add := by intros; rfl }
  let : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over Y)) := by
    letI := derivedSheafLocallySmall ((ringCatSheaf T).over Y)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let : HasDerivedCategory (Sheaf (K.over Y) AddCommGrpCat.{u}) := HasDerivedCategory.standard _
  have hZG : (SheafOfModules.overFunctor.{u} (ringCatSheaf T) Q).mapDerivedCategory.obj Z ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
          ((SheafOfModules.overMap (ringCatSheaf T) γ.hom).map d) (by decide)) :=
    hZ ≪≫ (Sheaf.ringedToposTotalLeftPullback R (T.over Q) v).mapIso hZ' ≪≫ p
  obtain ⟨hH⟩ := overFunctor_double_transport (ringCatSheaf T) γ Z d hZG
  exact overPullback_double_of_overFunctor_double (ringCatSheaf T) Y Z Krep hKrep d hH

end HodgeAtoms
