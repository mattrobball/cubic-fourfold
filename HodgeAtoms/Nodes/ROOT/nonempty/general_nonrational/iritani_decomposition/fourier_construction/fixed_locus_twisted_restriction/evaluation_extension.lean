module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import StacksFrontier.Algebra.Homology.DoubleMappingCone
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory DerivedCategory.HomologySequence

namespace HodgeAtoms

/-- The cone of an evaluation differential lifted in the derived category
has a presentation with unchanged degree zero term. Its negative term is
an extension, even when the lift has no global chain representative. -/
theorem bigJFixed_evaluation_extension {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {D B A : C} (d : D ⟶ B) {E F : DerivedCategory C}
    {j : (singleFunctor C 0).obj B ⟶ E} {δ : E ⟶ ((singleFunctor C 0).obj D)⟦1⟧}
    (abs : Triangle.mk ((singleFunctor C 0).map d) j δ ∈ distTriang _)
    {u : (singleFunctor C 0).obj A ⟶ E} {v : E ⟶ F}
    {w : F ⟶ ((singleFunctor C 0).obj A)⟦1⟧}
    (rel : Triangle.mk u v w ∈ distTriang _) :
    ∃ (M : C) (i : D ⟶ M) (π : M ⟶ A) (z : i ≫ π = 0) (m : M ⟶ B),
      (ShortComplex.mk i π z).ShortExact ∧ i ≫ m = d ∧
      Nonempty (Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) m (by decide)) ≅ F) := by
  let S := singleFunctor C 0
  let H := homologyFunctor C 0
  obtain ⟨Z,l,r,tri⟩ := distinguished_cocone_triangle₁ (j ≫ v)
  let O := Triangulated.someOctahedron' (show j ≫ v = j ≫ v from rfl) abs rel tri
  have : Z.IsGE 0 := TStructure.t.isGE₂ _ O.mem 0
    (show (S.obj D).IsGE 0 by infer_instance) (show (S.obj A).IsGE 0 by infer_instance)
  have : Z.IsLE 0 := TStructure.t.isLE₂ _ O.mem 0
    (show (S.obj D).IsLE 0 by infer_instance) (show (S.obj A).IsLE 0 by infer_instance)
  obtain ⟨M,⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z 0
  let i := S.preimage (O.m₁ ≫ e.hom)
  let π := S.preimage (e.inv ≫ O.m₃)
  let m := S.preimage (e.inv ≫ l)
  have hi : S.map i = O.m₁ ≫ e.hom := S.map_preimage _
  have hp : S.map π = e.inv ≫ O.m₃ := S.map_preimage _
  have hm : S.map m = e.inv ≫ l := S.map_preimage _
  have z : i ≫ π = 0 := by
    apply S.map_injective
    rw [Functor.map_comp, hi, hp, Category.assoc, Iso.hom_inv_id_assoc, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ O.mem
  refine ⟨M,i,π,z,m,?_,?_,?_⟩
  · let T := ShortComplex.mk (H.map O.m₁) (H.map O.m₃)
      (by rw [← Functor.map_comp, show O.m₁ ≫ O.m₃ = 0 from comp_distTriang_mor_zero₁₂ _ O.mem,
        Functor.map_zero])
    have ht : T.ShortExact := by
      refine {
        exact := exact₂ _ O.mem 0
        mono_f := (mono_homologyMap_mor₁_iff _ O.mem (-1) 0).mpr ?_
        epi_g := (epi_homologyMap_mor₂_iff _ O.mem 0 1).mpr ?_ }
      · exact (isZero_of_isGE (S.obj A) 0 (-1) (by decide)).eq_of_src _ _
      · exact (isZero_of_isLE (S.obj D) 0 1 (by decide)).eq_of_tgt _ _
    let a := singleFunctorCompHomologyFunctorIso C 0
    refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (a.app D)
      (H.mapIso e ≪≫ a.app M) (a.app A) ?_ ?_) ht
    · change (a.app D).hom ≫ i = H.map O.m₁ ≫ H.map e.hom ≫ (a.app M).hom
      rw [← Category.assoc, ← Functor.map_comp, ← hi]
      exact (a.hom.naturality i).symm
    · change (H.map e.hom ≫ (a.app M).hom) ≫ π = H.map O.m₃ ≫ (a.app A).hom
      have nat : H.map (S.map π) ≫ (a.app A).hom = (a.app M).hom ≫ π := a.hom.naturality π
      rw [Category.assoc, ← nat, ← Category.assoc, ← Functor.map_comp, hp, Iso.hom_inv_id_assoc]
  · apply S.map_injective
    rw [Functor.map_comp, hi, hm, Category.assoc, Iso.hom_inv_id_assoc]
    exact O.comm₁
  · have dbl := Stacks.CochainComplex.doubleTriangleQ_distinguished m
      (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)
    let iso := isoTriangleOfIso₁₂ _ _ dbl tri e.symm (Iso.refl _) (by
      change S.map m ≫ 𝟙 _ = e.inv ≫ l
      rw [hm, Category.comp_id])
    exact ⟨Triangle.π₃.mapIso iso⟩

end HodgeAtoms
