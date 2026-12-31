module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution

public section

open CategoryTheory

namespace HodgeAtoms

universe u v w t

/-- Postcomposition covariance of `CochainComplex.extAddEquivHomologyOfResolution`:
for a chain endomorphism `ψ` of an acyclic resolution lifting an endomorphism `m` of the
resolved object, the equivalence carries postcomposition with `Ext.mk₀ m` to the homology
map induced by the evaluation of `ψ` under `G`. -/
@[blueprint "dolbeault_canonical_isomorphism_linear.resolution_covariance"]
theorem extAddEquivHomologyOfResolution_comp_mk₀
    {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {F : C} {K : CochainComplex C ℕ} (ι : F ⟶ K.X 0) [Mono ι]
    (hι : ι ≫ K.d 0 1 = 0)
    (hι' : (ShortComplex.mk ι (K.d 0 1) hι).Exact)
    (hK : ∀ j, K.ExactAt (j + 1))
    {P : C} (hP : ∀ j k, Subsingleton (CategoryTheory.Abelian.Ext.{w} P (K.X j) (k + 1)))
    (G : C ⥤ AddCommGrpCat.{t}) [G.Additive]
    (R : (G ⋙ CategoryTheory.forget AddCommGrpCat).CorepresentableBy P)
    {m : F ⟶ F} {ψ : K ⟶ K} (hψ : ι ≫ ψ.f 0 = m ≫ ι)
    (n : ℕ) (a : CategoryTheory.Abelian.Ext.{w} P F n) :
    CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hK hP G R n
        (a.comp (CategoryTheory.Abelian.Ext.mk₀ m) (add_zero n)) =
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n
        (CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hK hP G R n a) := by
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective
    (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homologyπ n)).1 inferInstance
      (CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hK hP G R n a)
  obtain ⟨f, hc⟩ : ∃ f : P ⟶ K.X n,
      (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles n) z = R.homEquiv f :=
    ⟨_, (R.homEquiv.apply_symm_apply _).symm⟩
  have hf : f ≫ K.d n (n + 1) = 0 := by
    rw [← R.homEquiv.symm_apply_apply f, ← hc]
    exact K.homEquiv_symm_iCycles_comp_d R n (n + 1) z
  have ha : K.extMk ι hι hι' hK f hf = a := by
    apply (CochainComplex.extAddEquivHomologyOfResolution ι hι hι' hK hP G R n).injective
    rw [CochainComplex.extAddEquivHomologyOfResolution_extMk ι hι hι' hK hP G R f hf z hc]
    exact hz
  have hc' : (((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).iCycles n)
        (HomologicalComplex.cyclesMap
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n z) =
      R.homEquiv (f ≫ ψ.f n) := by
    rw [R.homEquiv_comp, ← hc]
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n) z
  rw [← ha, CochainComplex.extMk_comp_mk₀ ι hι hι' hK ι hι hι' hK hψ f hf,
    CochainComplex.extAddEquivHomologyOfResolution_extMk ι hι hι' hK hP G R _ _ _ hc',
    CochainComplex.extAddEquivHomologyOfResolution_extMk ι hι hι' hK hP G R f hf z hc]
  exact (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n) z).symm

end HodgeAtoms
