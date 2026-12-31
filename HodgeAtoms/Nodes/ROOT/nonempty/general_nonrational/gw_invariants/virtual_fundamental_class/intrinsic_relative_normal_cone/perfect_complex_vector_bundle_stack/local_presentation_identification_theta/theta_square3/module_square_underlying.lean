module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- Pasting of the squares which compare two transposes with their underlying maps. -/
theorem paste_underlying_square {𝒞 : Type*} [Category* 𝒞] {P A B A₂ B₂ K K₂ : 𝒞}
    {p₁ : P ⟶ A} {c : A ⟶ B} {p₂ : P ⟶ A₂} {c' : A₂ ⟶ B₂} {t' : B₂ ⟶ B}
    {κ : B ⟶ K} {κ₂ : B₂ ⟶ K₂} {β : K₂ ⟶ K} {x : A ⟶ K} {x₂ : A₂ ⟶ K₂}
    (h : p₁ ≫ c = p₂ ≫ c' ≫ t') (t2 : t' ≫ κ = κ₂ ≫ β)
    (c1 : c ≫ κ = x) (c2 : c' ≫ κ₂ = x₂) :
    p₁ ≫ x = p₂ ≫ x₂ ≫ β := by
  subst c1 c2
  have h' := congrArg (fun m => m ≫ κ) h
  simp only [Category.assoc, t2] at h'
  simpa only [Category.assoc] using h'

/-- The image under a functor of an equality between a composite of two and one of three maps. -/
private theorem map_two_three {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (U : 𝒞 ⥤ 𝒟)
    {P A B A₂ B₂ : 𝒞} {p₁ : P ⟶ A} {c : A ⟶ B} {p₂ : P ⟶ A₂} {c' : A₂ ⟶ B₂} {t' : B₂ ⟶ B}
    (h : p₁ ≫ c = p₂ ≫ c' ≫ t') : U.map p₁ ≫ U.map c = U.map p₂ ≫ U.map c' ≫ U.map t' := by
  rw [← U.map_comp, h, U.map_comp, U.map_comp]

set_option backward.isDefEq.respectTransparency false

section underlying

variable {C₀ C₁ D₀ D₁ : Type w} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory D₀]
  [SmallCategory D₁]
  {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
  {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
  [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K₀ AddCommGrpCat.{w}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R₀ : Sheaf J₀ CommRingCat.{w}} {R₁ : Sheaf J₁ CommRingCat.{w}}
  {S₀ : Sheaf K₀ CommRingCat.{w}} {S₁ : Sheaf K₁ CommRingCat.{w}}

/-- On underlying sheaves of sets, the comparison of the module direct image along a composite
is the identity. -/
theorem moduleDirectImageCompIso_hom_underlying (f : RingedToposMorphism R₀ R₁)
    (g : RingedToposMorphism R₁ S₁) (N : SheafOfModules.{w} (ringCatSheaf S₁)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})
    U.map ((moduleDirectImageCompIso f g).hom.app N) ≫
        (eqToIso (moduleDirectImage_comp_underlying (RingedToposMorphism.comp f g))).hom.app N =
      (eqToIso (moduleDirectImage_comp_underlying f)).hom.app ((moduleDirectImage g).obj N) ≫
        f.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g)).hom.app N) := by
  intro U
  have k1 : f.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g)).hom.app N) = 𝟙 _ :=
    (congrArg f.geometric.R.map
      (show (eqToIso (moduleDirectImage_comp_underlying g)).hom.app N = 𝟙 _ by
        ext V x
        rfl)).trans (f.geometric.R.map_id _)
  refine Eq.trans ?_ (congrArg (fun q => (eqToIso (moduleDirectImage_comp_underlying f)).hom.app
    ((moduleDirectImage g).obj N) ≫ q) k1.symm)
  ext V x
  rfl

/-- On underlying sheaves of sets, the comparison of module direct images along a 2-isomorphism
is the inverse of its direct-image half. -/
theorem moduleDirectImageTwoIso_hom_underlying {f f' : RingedToposMorphism R₀ S₀}
    (t : RingedToposMorphism.Iso f f') (N : SheafOfModules.{w} (ringCatSheaf S₀)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})
    let W := SheafOfModules.toSheaf (ringCatSheaf S₀) ⋙ sheafCompose K₀ (forget AddCommGrpCat.{w})
    U.map ((moduleDirectImageTwoIso t).hom.app N) ≫
        (eqToIso (moduleDirectImage_comp_underlying f)).hom.app N =
      (eqToIso (moduleDirectImage_comp_underlying f')).hom.app N ≫
        t.toGeometricIso.beta.inv.app (W.obj N) := by
  intro U W
  ext V x
  rfl

/-- The comparison of module pullbacks around a square of ringed topoi, transposed to direct
images, is the comparison of module direct images around the square. -/
theorem modulePullback_square_transpose
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    (X : SheafOfModules.{w} (ringCatSheaf R₀)) (N : SheafOfModules.{w} (ringCatSheaf S₁))
    (k : (modulePullback S₀ S₁ g').obj ((modulePullback R₀ S₀ v).obj X) ⟶ N) :
    ((modulePullbackDirectImageAdjunction R₀ R₁ g).comp
        (modulePullbackDirectImageAdjunction R₁ S₁ v')).homEquiv X N
          (((modulePullbackCompIso g v').inv.app X ≫ (modulePullbackTwoIso e).hom.app X ≫
            (modulePullbackCompIso v g').hom.app X) ≫ k) ≫
        (moduleDirectImageCompIso g v').hom.app N =
      ((modulePullbackDirectImageAdjunction R₀ S₀ v).comp
        (modulePullbackDirectImageAdjunction S₀ S₁ g')).homEquiv X N k ≫
        (moduleDirectImageCompIso v g').hom.app N ≫ (moduleDirectImageTwoIso e).hom.app N := by
  let y := ((modulePullbackCompIso g v').inv.app X ≫ (modulePullbackTwoIso e).hom.app X ≫
            (modulePullbackCompIso v g').hom.app X) ≫ k
  let χ := (modulePullbackTwoIso e).hom.app X ≫ (modulePullbackCompIso v g').hom.app X ≫ k
  have hy : (modulePullbackCompIso g v').hom.app X ≫ y = χ := by
    simp only [y, χ, Category.assoc, Iso.hom_inv_id_app_assoc]
  have h1 := modulePullback_homEquiv_comp v g' (RingedToposMorphism.comp g v') e
    (𝟙 ((modulePullback R₀ S₀ v).obj X)) k χ (by
      rw [CategoryTheory.Functor.map_id]
      exact congrArg (fun m => (modulePullbackTwoIso e).hom.app X ≫
        (modulePullbackCompIso v g').hom.app X ≫ m) (Category.id_comp k).symm)
  have h2 := modulePullback_homEquiv_comp g v' (RingedToposMorphism.comp g v')
    (RingedToposMorphism.Iso.refl _) (𝟙 ((modulePullback R₀ R₁ g).obj X)) y χ (by
      rw [CategoryTheory.Functor.map_id, modulePullback_coherence.{w}.1]
      exact hy.symm.trans ((congrArg (fun m => (modulePullbackCompIso g v').hom.app X ≫ m)
        (Category.id_comp y).symm).trans (Category.id_comp _).symm))
  have e1 : ((modulePullbackDirectImageAdjunction R₀ S₀ v).comp
      (modulePullbackDirectImageAdjunction S₀ S₁ g')).homEquiv X N k =
      (modulePullbackDirectImageAdjunction R₀ S₀ v).homEquiv _ _ (𝟙 _) ≫
        (moduleDirectImage v).map
          ((modulePullbackDirectImageAdjunction S₀ S₁ g').homEquiv _ _ k) := by
    rw [Adjunction.comp_homEquiv, ← Adjunction.homEquiv_naturality_right, Category.id_comp]
    rfl
  have e2 : ((modulePullbackDirectImageAdjunction R₀ R₁ g).comp
      (modulePullbackDirectImageAdjunction R₁ S₁ v')).homEquiv X N y =
      (modulePullbackDirectImageAdjunction R₀ R₁ g).homEquiv _ _ (𝟙 _) ≫
        (moduleDirectImage g).map
          ((modulePullbackDirectImageAdjunction R₁ S₁ v').homEquiv _ _ y) := by
    rw [Adjunction.comp_homEquiv, ← Adjunction.homEquiv_naturality_right, Category.id_comp]
    rfl
  rw [← Category.assoc, ← e1] at h1
  rw [← Category.assoc, ← e2] at h2
  refine Eq.trans ?_ (h2.symm.trans h1)
  rw [moduleDirectImageTwoIso_refl]
  exact congrArg (fun m => _ ≫ m) (Category.comp_id _).symm

/-- The comparison of module pullbacks around a square of ringed topoi, transposed to direct
images and read on underlying sheaves of sets, is the inverse of the direct-image half of the
square. -/
theorem modulePullback_square_transpose_underlying
    (g : RingedToposMorphism R₀ R₁) (v' : RingedToposMorphism R₁ S₁)
    (v : RingedToposMorphism R₀ S₀) (g' : RingedToposMorphism S₀ S₁)
    (e : RingedToposMorphism.Iso (RingedToposMorphism.comp g v') (RingedToposMorphism.comp v g'))
    (X : SheafOfModules.{w} (ringCatSheaf R₀)) (N : SheafOfModules.{w} (ringCatSheaf S₁))
    (k : (modulePullback S₀ S₁ g').obj ((modulePullback R₀ S₀ v).obj X) ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R₀) ⋙ sheafCompose J₀ (forget AddCommGrpCat.{w})
    let W' := SheafOfModules.toSheaf (ringCatSheaf S₁) ⋙ sheafCompose K₁ (forget AddCommGrpCat.{w})
    U.map (((modulePullbackDirectImageAdjunction R₀ R₁ g).comp
        (modulePullbackDirectImageAdjunction R₁ S₁ v')).homEquiv X N
          (((modulePullbackCompIso g v').inv.app X ≫ (modulePullbackTwoIso e).hom.app X ≫
            (modulePullbackCompIso v g').hom.app X) ≫ k)) ≫
        (eqToIso (moduleDirectImage_comp_underlying g)).hom.app ((moduleDirectImage v').obj N) ≫
        g.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying v')).hom.app N) =
      U.map (((modulePullbackDirectImageAdjunction R₀ S₀ v).comp
        (modulePullbackDirectImageAdjunction S₀ S₁ g')).homEquiv X N k) ≫
        (eqToIso (moduleDirectImage_comp_underlying v)).hom.app ((moduleDirectImage g').obj N) ≫
        v.geometric.R.map ((eqToIso (moduleDirectImage_comp_underlying g')).hom.app N) ≫
        e.toGeometricIso.beta.inv.app (W'.obj N) := by
  intro U W'
  exact (paste_underlying_square (map_two_three U (modulePullback_square_transpose g v' v g' e X N k))
    (moduleDirectImageTwoIso_hom_underlying e N)
    (moduleDirectImageCompIso_hom_underlying g v' N)
    (moduleDirectImageCompIso_hom_underlying v g' N)).trans
    (congrArg (fun m => U.map (((modulePullbackDirectImageAdjunction R₀ S₀ v).comp
        (modulePullbackDirectImageAdjunction S₀ S₁ g')).homEquiv X N k) ≫ m)
      (Category.assoc _ _ _))

end underlying

end HodgeAtoms.Stack
