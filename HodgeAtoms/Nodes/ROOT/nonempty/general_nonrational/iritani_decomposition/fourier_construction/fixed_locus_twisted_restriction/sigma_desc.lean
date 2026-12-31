module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import TauCeti.AlgebraicGeometry.Limits.Coproduct
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
/-- Maps to a sheaf glue uniquely from pullbacks to the disjoint summands of the base. -/
@[blueprint "HodgeAtoms.bigJFixed_sigma_desc"]
theorem bigJFixed_sigma_desc {J : Type} (U : J → Scheme.{0})
    {R Z : SchemePresheaf.{0}} (r : R ⟶ yoneda.obj (∐ U))
    {X : J → SchemePresheaf.{0}} (l : ∀ j, X j ⟶ R)
    (b : ∀ j, X j ⟶ yoneda.obj (U j))
    (pb : ∀ j, IsPullback (l j) (b j) r (yoneda.map (Sigma.ι U j)))
    (hZ : Presheaf.IsSheaf Scheme.fppfTopology Z) (g : ∀ j, X j ⟶ Z) :
    ∃! m : R ⟶ Z, ∀ j, l j ≫ m = g j := by
  classical
  have sh := (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology Z).mp hZ
  let D := Sieve.ofArrows U (Sigma.ι U)
  have cov : D ∈ Scheme.fppfTopology (∐ U) :=
    Scheme.zariskiTopology_le_fppfTopology _
      (Precoverage.generate_mem_toGrothendieck (sigmaOpenCover U).mem₀)
  have key (T : Scheme.{0}) (x : yoneda.obj T ⟶ R) :
      ∃! t : Z.obj (op T), ∀ {W : Scheme.{0}} (v : W ⟶ T) (i : J)
        (y : yoneda.obj W ⟶ X i), y ≫ l i = yoneda.map v ≫ x →
          Z.map v.op t = yonedaEquiv (y ≫ g i) := by
    let μ := yoneda.preimage (x ≫ r)
    have hμ : yoneda.map μ = x ≫ r := yoneda.map_preimage _
    let S := D.pullback μ
    have hs : S ∈ Scheme.fppfTopology T := Scheme.fppfTopology.pullback_stable μ cov
    have mem {W : Scheme.{0}} (v : W ⟶ T) (i : J) (y : yoneda.obj W ⟶ X i)
        (hy : y ≫ l i = yoneda.map v ≫ x) :
        v ≫ μ = yoneda.preimage (y ≫ b i) ≫ Sigma.ι U i := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, hμ, yoneda.map_preimage,
        Category.assoc, ← (pb i).w, ← Category.assoc y, hy, Category.assoc]
    have lift {W : Scheme.{0}} (v : W ⟶ T) (hv : S v) :
        ∃ i, ∃ y : yoneda.obj W ⟶ X i, y ≫ l i = yoneda.map v ≫ x := by
      obtain ⟨i,a,ha⟩ := (Sieve.mem_ofArrows_iff U (Sigma.ι U) (v ≫ μ)).mp hv
      have eq : (yoneda.map v ≫ x) ≫ r = yoneda.map a ≫ yoneda.map (Sigma.ι U i) := by
        rw [Category.assoc, ← hμ, ← Functor.map_comp, ha, Functor.map_comp]
      exact ⟨i, (pb i).lift _ _ eq, (pb i).lift_fst _ _ eq⟩
    have eqval {W : Scheme.{0}} (v : W ⟶ T) (i j : J)
        (y : yoneda.obj W ⟶ X i) (z : yoneda.obj W ⟶ X j)
        (hy : y ≫ l i = yoneda.map v ≫ x) (hz : z ≫ l j = yoneda.map v ≫ x) :
        yonedaEquiv (y ≫ g i) = yonedaEquiv (z ≫ g j) := by
      by_cases hij : i = j
      · subst j
        have hm : Mono (l i) := by
          constructor
          intro V a c ha
          apply (pb i).hom_ext ha
          apply (cancel_mono (yoneda.map (Sigma.ι U i))).mp
          rw [Category.assoc, Category.assoc, ← (pb i).w, ← Category.assoc, ha, Category.assoc]
        rw [(cancel_mono (l i)).mp (hy.trans hz.symm)]
      · have : IsEmpty W := by
          refine ⟨fun w => hij ?_⟩
          apply (sigmaι_apply_mem_range_sigmaι_iff (yoneda.preimage (y ≫ b i) w)).mp
          exact ⟨yoneda.preimage (z ≫ b j) w, congrArg (fun a : W ⟶ ∐ U => a w)
            ((mem v j z hz).symm.trans (mem v i y hy))⟩
        have hbot : (⊥ : Sieve W) ∈ Scheme.fppfTopology W :=
          Scheme.zariskiTopology_le_fppfTopology _ (Scheme.bot_mem_grothendieckTopology W)
        exact (sh _ hbot).isSeparatedFor.ext (fun {_} {_} h => False.elim h)
    choose i y hy using @lift
    let a : Presieve.FamilyOfElements Z S.arrows :=
      fun W v hv => yonedaEquiv (y v hv ≫ g (i v hv))
    have ha : a.Compatible := by
      apply (Presieve.compatible_iff_sieveCompatible a).mpr
      intro W V v w hv
      dsimp only [a]
      rw [yonedaEquiv_naturality, ← Category.assoc]
      exact eqval _ _ _ _ _ (hy _ _) (by rw [Category.assoc, hy, Functor.map_comp, Category.assoc])
    obtain ⟨t,ht,hu⟩ := sh S hs a ha
    refine ⟨t, ?_, fun t' ht' => hu t' (fun W v hv => ht' v _ _ (hy v hv))⟩
    intro W v j z hz
    have hv : S v := (Sieve.mem_ofArrows_iff U (Sigma.ι U) (v ≫ μ)).mpr ⟨j, _, mem v j z hz⟩
    rw [ht v hv]
    exact eqval v _ j _ z (hy v hv) hz
  choose t ht using fun T x => (key T x).exists
  let m : R ⟶ Z :=
    { app := fun T => TypeCat.ofHom fun x => t T.unop (yonedaEquiv.symm x)
      naturality := by
        intro T W v
        ext x
        change t W.unop (yonedaEquiv.symm (R.map v x)) = Z.map v (t T.unop (yonedaEquiv.symm x))
        apply (key _ _).unique (ht _ _)
        intro V w i y hy
        rw [← Functor.map_comp_apply]
        apply ht T.unop _ (w ≫ v.unop) i y
        rw [hy, Functor.map_comp, Category.assoc, yonedaEquiv_symm_naturality_left v.unop]
        rfl }
  refine ⟨m, ?_, ?_⟩
  · intro j
    ext T x
    have h := ht T.unop (yonedaEquiv.symm ((l j).app T x)) (𝟙 _) j (yonedaEquiv.symm x)
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp, yonedaEquiv_symm_naturality_right])
    rw [op_id, Z.map_id, yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact h
  · intro m' hm
    ext T x
    apply (key T.unop (yonedaEquiv.symm x)).unique _ (ht _ _)
    intro W v j y hy
    rw [← hm, ← Category.assoc, hy, Category.assoc, ← yonedaEquiv_naturality,
      yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
end HodgeAtoms
