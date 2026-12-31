module
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_section

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms

/-- For two complexes concentrated in degree zero, a triangle over an
epimorphism on homology identifies its third vertex with the shifted kernel. -/
theorem bigJFixed_kernel_shift {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B D : DerivedCategory C} {p : A ⟶ B} {b : B ⟶ D} {c : D ⟶ A⟦(1 : ℤ)⟧}
    (tri : Triangle.mk p b c ∈ distTriang _)
    {U V : C} (d : U ⟶ V) [Epi d] :
    let L := DerivedCategory.singleFunctor C 0
    let H := DerivedCategory.homologyFunctor C 0
    ∀ (_e : A ≅ L.obj U) (_f : B ≅ L.obj V)
      (w : H.obj A ≅ U) (z : H.obj B ≅ V),
      H.map p ≫ z.hom = w.hom ≫ d → Nonempty (D ≅ (L.obj (kernel d))⟦(1 : ℤ)⟧) := by
  intro L H e f w z h
  let ε : L ⋙ H ≅ 𝟭 C := DerivedCategory.singleFunctorCompHomologyFunctorIso C 0
  have : (L ⋙ H).IsEquivalence := Functor.isEquivalence_of_iso ε.symm
  have lift {X : DerivedCategory C} {Y : C} (a : X ≅ L.obj Y) (v : H.obj X ≅ Y) :
      ∃ i : X ≅ L.obj Y, H.map i.hom ≫ ε.hom.app Y = v.hom := by
    let g := (H.mapIso a).symm ≪≫ v ≪≫ ε.symm.app Y
    let k : Y ≅ Y := (L ⋙ H).preimageIso g
    have hk : H.map (L.map k.hom) = H.map a.inv ≫ v.hom ≫ ε.inv.app Y :=
      (L ⋙ H).map_preimage g.hom
    refine ⟨a ≪≫ L.mapIso k, ?_⟩
    change H.map (a.hom ≫ L.map k.hom) ≫ _ = _
    rw [H.map_comp, hk]
    simp
  obtain ⟨i,hi⟩ := lift e w
  obtain ⟨j,hj⟩ := lift f z
  have sq : p ≫ j.hom = i.hom ≫ L.map d := by
    apply (cancel_epi i.inv).mp
    apply (bigJFixed_singleH0 U V).1
    change H.map _ = H.map _
    have hn : H.map (L.map d) ≫ ε.hom.app V = ε.hom.app U ≫ d := ε.hom.naturality d
    apply (cancel_mono (ε.hom.app V)).mp
    simp only [H.map_comp, Category.assoc, hj, hn, h, ← hi]
  have hs : (ShortComplex.mk (kernel.ι d) d (kernel.condition d)).ShortExact :=
    ⟨by apply ShortComplex.exact_of_f_is_kernel; exact kernelIsKernel d⟩
  exact ⟨Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ tri
    ((rotate_distinguished_triangle _).mp hs.singleTriangle_distinguished) i j sq)⟩

end HodgeAtoms
