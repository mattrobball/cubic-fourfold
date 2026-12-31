module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.biprod_triangle

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory DerivedCategory.HomologySequence
namespace HodgeAtoms

/-- Two presentations by objects in the heart with the same cone give
two short exact sequences with a common middle object. -/
theorem bigJFixed_kernel_extension {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {D B A K : C} {E : DerivedCategory C}
    {i : (singleFunctor C 0).obj D ⟶ (singleFunctor C 0).obj B}
    {j : (singleFunctor C 0).obj B ⟶ E} {δ : E ⟶ ((singleFunctor C 0).obj D)⟦1⟧}
    {k : (singleFunctor C 0).obj K ⟶ (singleFunctor C 0).obj A}
    {l : (singleFunctor C 0).obj A ⟶ E} {ε : E ⟶ ((singleFunctor C 0).obj K)⟦1⟧}
    (h₁ : Triangle.mk i j δ ∈ distTriang _) (h₂ : Triangle.mk k l ε ∈ distTriang _) :
    ∃ M : C, (∃ (a : D ⟶ M) (b : M ⟶ A) (z : a ≫ b = 0), (ShortComplex.mk a b z).ShortExact) ∧
      ∃ (a : K ⟶ M) (b : M ⟶ B) (z : a ≫ b = 0), (ShortComplex.mk a b z).ShortExact := by
  let S := singleFunctor C 0
  let H := homologyFunctor C 0
  let e := singleFunctorCompHomologyFunctorIso C 0
  obtain ⟨Z,g,w,hg⟩ := distinguished_cocone_triangle₁ (biprod.desc j l)
  have aux {X Y : C} {V : DerivedCategory C} {a : S.obj X ⟶ Z}
      {b : Z ⟶ V} {c : V ⟶ (S.obj X)⟦1⟧}
      (h : Triangle.mk a b c ∈ distTriang _) (t : V ≅ S.obj Y) :
      ∃ (u : X ⟶ H.obj Z) (v : H.obj Z ⟶ Y) (z : u ≫ v = 0), (ShortComplex.mk u v z).ShortExact := by
    let d := H.mapIso t ≪≫ e.app Y
    have hz : H.map a ≫ H.map b = 0 := by
      rw [← H.map_comp, show a ≫ b = 0 from comp_distTriang_mor_zero₁₂ _ h, H.map_zero]
    have ht : (ShortComplex.mk _ _ hz).ShortExact := by
      refine { exact := exact₂ _ h 0
               mono_f := (mono_homologyMap_mor₁_iff _ h (-1) 0).mpr ?_
               epi_g := (epi_homologyMap_mor₂_iff _ h 0 1).mpr ?_ }
      · exact ((isZero_of_isGE (S.obj Y) 0 (-1) (by decide)).of_iso
          ((homologyFunctor C (-1)).mapIso t)).eq_of_src _ _
      · exact (isZero_of_isLE (S.obj X) 0 1 (by decide)).eq_of_tgt _ _
    refine ⟨(e.app X).inv ≫ H.map a, H.map b ≫ d.hom, ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc (H.map a), hz, zero_comp, comp_zero]
    · exact ShortComplex.shortExact_of_iso
        (ShortComplex.isoMk (S₁ := ShortComplex.mk _ _ hz) (e.app X) (Iso.refl (H.obj Z)) d
          (by simp) (by simp)) ht
  let O₁ := Triangulated.someOctahedron' (biprod.inl_desc j l)
    (inv_rot_of_distTriang _ (binaryBiproductTriangle_distinguished (S.obj B) (S.obj A))) hg h₁
  let O₂ := Triangulated.someOctahedron' (biprod.inr_desc j l)
    (inv_rot_of_distTriang _ (biprod_inr_fst_distinguished (S.obj B) (S.obj A))) hg h₂
  exact ⟨H.obj Z, aux (rot_of_distTriang _ O₁.mem) ((shiftEquiv _ 1).counitIso.app (S.obj A)),
    aux (rot_of_distTriang _ O₂.mem) ((shiftEquiv _ 1).counitIso.app (S.obj B))⟩
end HodgeAtoms
