module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- Sections of a module direct image along the relative Čech augmentation,
over any étale chart `U0` of `X`, are exactly the compatible families of
sections over all lifts `relativeCechEtaleLift U U0`, with compatibility by
`relativeCechEtaleLift.restrict` along
`relativeCechEtaleAugmentationNaturality` (step S2 of chartwise descent). -/
@[blueprint "relative_cech_module_direct_image_sections_equiv"]
noncomputable def relativeCechModuleDirectImageSectionsEquiv
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (Mt : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)) :
    ↥(((Sheaf.moduleDirectImage
        (relativeCotangentAugmentation hS f hf a hX)).obj Mt).val.obj (op U0)) ≃
    { fam : ∀ (U : SimplicialSpaceEtaleSite
        (strictifyRepresentedDiagram
          (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
      (p : relativeCechEtaleLift hS f hf a U U0), ↥(Mt.val.obj (op U)) //
      ∀ {U U'} (r : U ⟶ U') (p' : relativeCechEtaleLift hS f hf a U' U0),
        (Mt.val.map r.op) (fam U' p') =
          fam U (relativeCechEtaleLift.restrict hS f hf a r
            (relativeCechEtaleAugmentationNaturality hS f hf a r) p') } := by
  set ε := relativeCotangentAugmentation hS f hf a hX with hε
  let J := etaleTopology (StackInGroupoids.toSchPseudofunctor X)
  let K := SimplicialSpaceEtaleSite.topology
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))
  let F := (SheafOfModules.toSheaf (ringCatSheaf (TotalRing X hS f hf a)) ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Mt
  let ŷ := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U0)
  have hlift : ((ε.geometric.L.obj ŷ).obj) ≅
      relativeCechEtalePullbackRepresentable hS f hf a U0 :=
    (relativeCotangentAugmentationData hS f hf a hX).liftIdentification U0
  refine (Equiv.refl _).trans
    ((yonedaEquiv.symm.trans
      ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm).trans
      ((ε.geometric.adj.homEquiv ŷ F).symm.trans ⟨fun φ => ⟨fun U p =>
        φ.hom.app (op U) (hlift.inv.app (op U) p), ?_⟩, fun fam => ?_, ?_, ?_⟩))
  · intro U U' r p'
    show (F.obj.map r.op) (φ.hom.app (op U') (hlift.inv.app (op U') p')) =
      φ.hom.app (op U) (hlift.inv.app (op U)
        (relativeCechEtaleLift.restrict hS f hf a r
          (relativeCechEtaleAugmentationNaturality hS f hf a r) p'))
    rw [← φ.hom.naturality_apply r.op (hlift.inv.app (op U') p')]
    exact congrArg _ (hlift.inv.naturality_apply r.op p').symm
  · refine ObjectProperty.homMk (hlift.hom ≫ ⟨fun U => TypeCat.ofHom fun p => fam.1 U.unop p, ?_⟩)
    intro U U' r
    ext p'
    exact (fam.2 r.unop p').symm
  · intro φ
    apply ObjectProperty.hom_ext
    ext U x
    show (φ.hom.app U) (hlift.inv.app U (hlift.hom.app U x)) = (φ.hom.app U) x
    have h1 : hlift.inv.app U (hlift.hom.app U x) = x := by
      show (ConcreteCategory.hom (hlift.hom.app U ≫ hlift.inv.app U)) x = x
      rw [Iso.hom_inv_id_app]
      simp
    rw [h1]
  · intro fam
    apply Subtype.ext
    funext U p
    show fam.1 U (hlift.hom.app (op U) (hlift.inv.app (op U) p)) = fam.1 U p
    have h1 : hlift.hom.app (op U) (hlift.inv.app (op U) p) = p := by
      show (ConcreteCategory.hom (hlift.inv.app (op U) ≫ hlift.hom.app (op U))) p = p
      rw [Iso.inv_hom_id_app]
      rfl
    rw [h1]

/-- Pointwise naturality of `relativeCechModuleDirectImageSectionsEquiv` in the
module sheaf: the compatible-family component at a lift `(U, p)` of the image
of a section under the module direct image of a map `φ` is the image under `φ`
of the corresponding component. -/
theorem relativeCechModuleDirectImageSectionsEquiv_naturality
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    {Mt Mt' : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))}
    (φ : Mt ⟶ Mt')
    (U0 : AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X))
    (s : ↥(((Sheaf.moduleDirectImage
        (relativeCotangentAugmentation hS f hf a hX)).obj Mt).val.obj (op U0)))
    (U : SimplicialSpaceEtaleSite
        (strictifyRepresentedDiagram
          (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
    (p : relativeCechEtaleLift hS f hf a U U0) :
    ((relativeCechModuleDirectImageSectionsEquiv hS f hf a hX Mt' U0)
      (((Sheaf.moduleDirectImage
          (relativeCotangentAugmentation hS f hf a hX)).map φ).val.app (op U0) s)).1 U p
      = (φ.val.app (op U))
        ((relativeCechModuleDirectImageSectionsEquiv hS f hf a hX Mt U0 s).1 U p) := by
  let J := etaleTopology (StackInGroupoids.toSchPseudofunctor X)
  let K := SimplicialSpaceEtaleSite.topology
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))
  let G : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)) ⥤
      Sheaf K (Type (u + 1)) :=
    SheafOfModules.toSheaf (ringCatSheaf (TotalRing X hS f hf a)) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})
  let ŷ := (presheafToSheaf J (Type (u + 1))).obj (yoneda.obj U0)
  let hlift : (((relativeCotangentAugmentation hS f hf a hX).geometric.L.obj ŷ).obj) ≅
      relativeCechEtalePullbackRepresentable hS f hf a U0 :=
    (relativeCotangentAugmentationData hS f hf a hX).liftIdentification U0
  have hcomp : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
      (t : ↥(((Sheaf.moduleDirectImage
        (relativeCotangentAugmentation hS f hf a hX)).obj M).val.obj (op U0))),
      (relativeCechModuleDirectImageSectionsEquiv hS f hf a hX M U0 t).1 U p =
        ((((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv
            ŷ (G.obj M)).symm
          (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm (show
              (((relativeCotangentAugmentation hS f hf a hX).geometric.R.obj
                (G.obj M)).obj.obj (op U0)) from t)))).hom.app (op U)
          (hlift.inv.app (op U) p)) := by
    intro M t
    exact rfl
  rw [hcomp Mt' (((Sheaf.moduleDirectImage
      (relativeCotangentAugmentation hS f hf a hX)).map φ).val.app (op U0) s), hcomp Mt s]
  have hyon : yonedaEquiv.symm (((Sheaf.moduleDirectImage
        (relativeCotangentAugmentation hS f hf a hX)).map φ).val.app (op U0) s)
      = yonedaEquiv.symm s ≫
        ((relativeCotangentAugmentation hS f hf a hX).geometric.R.map (G.map φ)).hom := by
    exact ((yonedaEquiv_symm_naturality_right U0
      ((relativeCotangentAugmentation hS f hf a hX).geometric.R.map (G.map φ)).hom s).trans
      (congrArg yonedaEquiv.symm (Sheaf.moduleDirectImage_map_app
        (relativeCotangentAugmentation hS f hf a hX) φ (op U0) s).symm)).symm
  rw [hyon]
  have hsh : ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm s ≫
          ((relativeCotangentAugmentation hS f hf a hX).geometric.R.map (G.map φ)).hom)
      = ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm s) ≫
        (relativeCotangentAugmentation hS f hf a hX).geometric.R.map (G.map φ) := by
    apply ((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).injective
    rw [Adjunction.homEquiv_naturality_right]
    simp
  rw [hsh]
  have hadj : ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv
        ŷ (G.obj Mt')).symm
        (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm (yonedaEquiv.symm s) ≫
          (relativeCotangentAugmentation hS f hf a hX).geometric.R.map (G.map φ))
      = (((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv
            ŷ (G.obj Mt)).symm
          (((sheafificationAdjunction J (Type (u + 1))).homEquiv _ _).symm
            (yonedaEquiv.symm s))) ≫ G.map φ := by
    apply ((relativeCotangentAugmentation hS f hf a hX).geometric.adj.homEquiv
      ŷ (G.obj Mt')).injective
    rw [Adjunction.homEquiv_naturality_right]
    simp
    rfl
  rw [hadj]
  simp
  exact rfl

end HodgeAtoms.Stack
