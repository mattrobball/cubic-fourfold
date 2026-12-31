module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.two_term_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f

public section
open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The degree `-1` component of the termwise comparison built from an isomorphism of
differentials and postcomposed with a two-term comparison isomorphism is the identification
of the left terms followed by the given left component and the end-term identification. -/
theorem termComponent_left {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms D]
    [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {X₀ X₁ : C₂} {f : X₀ ⟶ X₁} {W : CochainComplex C₂ ℤ}
    (θ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      f (by decide) ≅ W)
    (hneg : X₀ = W.X (-1))
    (hθ1 : θ.hom.f (-1) =
      (HomologicalComplex.doubleXIso₀ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        f (by decide) ≪≫ eqToIso hneg).hom)
    {d : Arrow C₁} (e : F.mapArrow.obj d ≅ G.mapArrow.obj (Arrow.mk f))
    (h1 : ((cochainDoubleFunctor C₁ (-1)).obj d).X (-1) = d.left) :
    (((cochainDoubleFunctorMapComplexIso F (-1)).symm.app d ≪≫
        (cochainDoubleFunctor D (-1)).mapIso e ≪≫
        (cochainDoubleFunctorMapComplexIso G (-1)).app (Arrow.mk f)) ≪≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso θ).hom.f (-1) =
      eqToHom (congrArg F.obj h1) ≫ e.hom.left ≫ eqToHom (congrArg G.obj hneg) := by
  have h1' := (cochainDoubleFunctorMapComplexIso_inv_f F (-1) d).1
  have h2 := cochainDoubleFunctor_map_f0 (-1) e.hom
  have h3 := (cochainDoubleFunctorMapComplexIso_spec G (-1) (Arrow.mk f)).1
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, Functor.mapIso_hom,
    Functor.mapHomologicalComplex_map_f]
  rw [show ((cochainDoubleFunctorMapComplexIso F (-1)).symm.app d).hom.f (-1) =
      ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app d).f (-1) from rfl,
    show ((cochainDoubleFunctorMapComplexIso G (-1)).app (Arrow.mk f)).hom.f (-1) =
      ((cochainDoubleFunctorMapComplexIso G (-1)).hom.app (Arrow.mk f)).f (-1) from rfl,
    h1', h2, h3, hθ1]
  simp [Category.assoc, HomologicalComplex.doubleXIso₀, HomologicalComplex.doubleXIso₁,
    eqToHom_map]

/-- The degree `0` component of the termwise comparison built from an isomorphism of
differentials and postcomposed with a two-term comparison isomorphism is the identification
of the right terms followed by the given right component and the end-term identification. -/
theorem termComponent_right {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]
    [HasZeroMorphisms C₁] [HasZeroMorphisms C₂] [HasZeroMorphisms D]
    [HasZeroObject C₁] [HasZeroObject C₂] [HasZeroObject D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    {X₀ X₁ : C₂} {f : X₀ ⟶ X₁} {W : CochainComplex C₂ ℤ}
    (θ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      f (by decide) ≅ W)
    (hzero : X₁ = W.X 0)
    (hθ0 : θ.hom.f 0 =
      (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        f (by decide) (by decide) ≪≫ eqToIso hzero).hom)
    {d : Arrow C₁} (e : F.mapArrow.obj d ≅ G.mapArrow.obj (Arrow.mk f))
    (h0 : ((cochainDoubleFunctor C₁ (-1)).obj d).X 0 = d.right) :
    (((cochainDoubleFunctorMapComplexIso F (-1)).symm.app d ≪≫
        (cochainDoubleFunctor D (-1)).mapIso e ≪≫
        (cochainDoubleFunctorMapComplexIso G (-1)).app (Arrow.mk f)) ≪≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso θ).hom.f 0 =
      eqToHom (congrArg F.obj h0) ≫ e.hom.right ≫ eqToHom (congrArg G.obj hzero) := by
  have h1 := (cochainDoubleFunctorMapComplexIso_inv_f F (-1) d).2
  have h2 := cochainDoubleFunctor_map_f1 (-1) e.hom
  have h3 := (cochainDoubleFunctorMapComplexIso_spec G (-1) (Arrow.mk f)).2
  have hθ0' : θ.hom.f ((-1) + 1) =
      (HomologicalComplex.doubleXIso₁ (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        f (by decide) (by decide) ≪≫ eqToIso hzero).hom := hθ0
  show (((cochainDoubleFunctorMapComplexIso F (-1)).symm.app d ≪≫
        (cochainDoubleFunctor D (-1)).mapIso e ≪≫
        (cochainDoubleFunctorMapComplexIso G (-1)).app (Arrow.mk f)) ≪≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso θ).hom.f ((-1) + 1) = _
  simp only [Iso.trans_hom, HomologicalComplex.comp_f, Functor.mapIso_hom,
    Functor.mapHomologicalComplex_map_f]
  rw [show ((cochainDoubleFunctorMapComplexIso F (-1)).symm.app d).hom.f ((-1) + 1) =
      ((cochainDoubleFunctorMapComplexIso F (-1)).inv.app d).f ((-1) + 1) from rfl,
    show ((cochainDoubleFunctorMapComplexIso G (-1)).app (Arrow.mk f)).hom.f ((-1) + 1) =
      ((cochainDoubleFunctorMapComplexIso G (-1)).hom.app (Arrow.mk f)).f ((-1) + 1) from rfl,
    h1, h2, h3, hθ0']
  simp [Category.assoc, HomologicalComplex.doubleXIso₀, HomologicalComplex.doubleXIso₁,
    eqToHom_map]

end HodgeAtoms
