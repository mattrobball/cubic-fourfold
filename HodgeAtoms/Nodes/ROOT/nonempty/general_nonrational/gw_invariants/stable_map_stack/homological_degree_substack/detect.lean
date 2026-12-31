module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.Contractible
public section
open CategoryTheory AlgebraicTopology
namespace HodgeAtoms

/-- Detection of a homology sum by maps to a sphere: if a neighbourhood `U` of `N`
retracts to `N` up to homotopy, the classes of the central fibre components are hit by
the normalization map, the maps `h v` form the identity matrix on the component
classes, and the pushforwards of a nearby fibre class have constant degree `1` under
every `h v`, then the nearby class equals the central class in `H₂(C)`. -/
@[blueprint "detect_component_sum"]
theorem sum_integralHomologyMap_eq_of_detect {C P : Type} [TopologicalSpace C]
    [TopologicalSpace P] {N U : Set C} (r : C(↥U, ↥N))
    (H : (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, C)).Homotopic
      ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp r))
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (nu0 : I → C(P, ↥N)) (h : I → C(C, P))
    (F : C(Σ _ : I, P, ↥N)) (hF : ∀ (w : I) (x : P), F ⟨w, x⟩ = nu0 w x)
    (c : AlgebraicTopology.Singular.IntegralSingularHomology 2 ↥(TopCat.of P))
    (hgen : ∀ u, ∃ k : ℤ, u = k • c)
    (hc : ∀ k : ℤ, k • c = c → k = 1)
    (hmat : ∀ v w, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (h v))
      (IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w))) c) =
        (if v = w then (1 : ℤ) else 0) • c)
    (nu : J → C(P, C)) (hnu : ∀ j, Set.range (nu j) ⊆ U)
    (hsum : ∀ v, ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (h v))
      (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nu j)) c) = c)
    (hsurj : Function.Surjective (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom F))) :
    ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nu j)) c =
      ∑ w, IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w))) c := by
  classical
  -- Composition of integral homology pushforwards.
  have hcomp : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (f : C(X, Y)) (g : C(Y, Z))
      (x : AlgebraicTopology.Singular.IntegralSingularHomology 2 ↥(TopCat.of X)),
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (g.comp f)) x =
        IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom g)
          (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom f) x) := by
    intro X Y Z _ _ _ f g x
    simp [IntegralKronecker.integralHomologyMap_def]
  by_cases hP : Nonempty P
  · obtain ⟨p₀⟩ := hP
    -- Inclusions of components and coordinate projections of the disjoint union.
    let ι : I → C(P, Σ _ : I, P) := fun w =>
      ⟨fun x => (⟨w, x⟩ : Σ _ : I, P), by exact continuous_sigmaMk (i := w) (σ := fun _ : I => P)⟩
    let π : I → C(Σ _ : I, P, P) := fun w =>
      ⟨fun z => if z.1 = w then z.2 else p₀, by
        apply continuous_sigma
        intro v
        by_cases hv : v = w
        · subst hv
          exact continuous_id.congr (fun a => by simp)
        · exact (continuous_const : Continuous (fun _ : P => p₀)).congr (fun a => by simp [hv])⟩
    have hπι : ∀ (v w : I) (x : P), π w (ι v x) = if v = w then x else p₀ := by
      intro v w x
      rfl
    -- The identity of H₂ of the disjoint union decomposes over the components.
    have hid : ∀ y : AlgebraicTopology.Singular.IntegralSingularHomology 2
        ↥(TopCat.of (Σ _ : I, P)),
        y = ∑ w, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (ι w))
          (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (π w)) y) := by
      have hId : (∑ w, ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
            (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (π w)) ≫
          ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
            (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (ι w))) =
          𝟙 _ := by
        apply (TauCeti.isColimitCofanSingularHomology (fun _ => TopCat.of P) AddCommGrpCat
          (AddCommGrpCat.of ℤ) 2).hom_ext
        intro v
        simp only [Limits.Cofan.mk_ι_app]
        have hsum : ∀ u : I, ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.sigmaι (fun _ => TopCat.of P) u) ≫
            (∑ w, ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
                (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (π w)) ≫
              ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
                (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (ι w))) =
            ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.sigmaι (fun _ => TopCat.of P) u) ≫ 𝟙 _ := by
          intro u
          rw [Preadditive.comp_sum]
          have hσι : TopCat.sigmaι (fun _ => TopCat.of P) u = TopCat.ofHom (ι u) := rfl
          refine (Finset.sum_eq_single u ?_ ?_).trans ?_
          · intro w _ hw
            have hcompι : (π w).comp (ι u) = ContinuousMap.const P p₀ := by
              ext x
              show π w (ι u x) = p₀
              rw [hπι]
              simp [show ¬(u = w) from fun h => hw h.symm]
            rw [hσι, ← Functor.map_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
              ← TopCat.ofHom_comp, ContinuousMap.comp_assoc, hcompι, TopCat.ofHom_comp, Functor.map_comp,
              TauCeti.singularHomologyFunctor_map_const_eq_zero (AddCommGrpCat.of ℤ) p₀ (by norm_num : (2 : ℕ) ≠ 0), Limits.zero_comp]
          · intro h
            exact (h (Finset.mem_univ u)).elim
          · have hcompι : (π u).comp (ι u) = ContinuousMap.id P := by
              ext x
              show π u (ι u x) = x
              rw [hπι]
              simp
            rw [hσι, ← Functor.map_comp, ← Functor.map_comp, ← TopCat.ofHom_comp,
              ← TopCat.ofHom_comp, ContinuousMap.comp_assoc, hcompι, TopCat.ofHom_comp, Functor.map_comp,
              TopCat.ofHom_id]
            simp
        exact hsum v.as
      intro y
      have hsumapply : ∀ {M N : AddCommGrpCat} (s : Finset I) (g : I → (M ⟶ N)) (z : M),
          ((∑ j ∈ s, g j).hom) z = ∑ j ∈ s, (g j).hom z := by
        intro M N s g z
        change (AddCommGrpCat.homAddEquiv (∑ j ∈ s, g j)) z = _
        rw [map_sum]
        exact AddMonoidHom.finsetSum_apply _ _ _
      calc y = ((∑ w, ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (π w)) ≫
            ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (ι w)))).hom y := by
            rw [hId]
            rfl
        _ = ∑ w, (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (π w)) ≫
            ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
              (AddCommGrpCat.of ℤ)).map (TopCat.ofHom (ι w))).hom y :=
            hsumapply _ _ _
        _ = ∑ w, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (ι w))
              (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (π w)) y) :=
            Finset.sum_congr rfl (fun w _ => by
              simp only [IntegralKronecker.integralHomologyMap_def, AddCommGrpCat.hom_comp,
                AddMonoidHom.comp_apply])
    -- Neighbourhood class and its retraction.
    let nuU : J → C(P, ↥U) := fun j =>
      ⟨fun x => ⟨nu j x, hnu j ⟨x, rfl⟩⟩, by fun_prop⟩
    let zU : AlgebraicTopology.Singular.IntegralSingularHomology 2 ↥(TopCat.of ↥U) :=
      ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nuU j)) c
    have hzU : IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, C))) zU =
        ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nu j)) c := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hcomp]
    have hhom : IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, C))) zU =
        IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp r)) zU := by
      have hfun := ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic
        (AddCommGrpCat.of ℤ) 2 H
      have := congrFun (congrArg (fun m => m.hom) hfun) zU
      simpa [IntegralKronecker.integralHomologyMap_def] using this
    obtain ⟨y, hy⟩ := hsurj (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom r) zU)
    choose k hk using fun w => hgen
      (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (π w)) y)
    have hΦy : IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp F)) y =
        ∑ w, k w • IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w))))
          c := by
      rw [hid y, map_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [hk w, ← hcomp (ι w) ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp F),
        map_zsmul]
      have hcompF : ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp F).comp (ι w) =
          (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w) := by
        ext x
        exact congrArg Subtype.val (hF w x)
      rw [hcompF]
    have key : (∑ w, k w • IntegralKronecker.integralHomologyMap 2
          (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w)))) c) =
        ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nu j)) c := by
      rw [← hΦy, hcomp F (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)) y, hy,
        ← hcomp r (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)) zU, ← hhom, hzU]
    have hk1 : ∀ v, k v = 1 := by
      intro v
      apply hc
      have happ := congrArg (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (h v))) key
      rw [map_sum] at happ
      have hL : (∑ w, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (h v))
            (k w • IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w)))) c)) =
          k v • c := by
        rw [Finset.sum_congr rfl (g := fun w => k w •
          IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (h v))
            (IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w)))) c))
          (fun w _ => map_zsmul _ _ _)]
        rw [Finset.sum_eq_single v]
        · rw [hmat v v]
          simp
        · intro w _ hw
          rw [hmat v w]
          simp [show ¬(v = w) from fun h => hw h.symm]
        · simp
      rw [hL] at happ
      rw [map_sum] at happ
      rw [hsum v] at happ
      exact happ
    calc ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (nu j)) c
        = ∑ w, k w • IntegralKronecker.integralHomologyMap 2
            (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w)))) c :=
          key.symm
      _ = ∑ w, IntegralKronecker.integralHomologyMap 2
            (TopCat.ofHom (((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, C)).comp (nu0 w)))) c :=
          Finset.sum_congr rfl (fun w _ => by rw [hk1 w, one_zsmul])
  · -- P empty: H₂(P) = 0, contradicting the infinite-order hypothesis on c.
    have hc0 : c = 0 := by
      haveI : DiscreteTopology P := ⟨by
        ext s
        rw [show s = ∅ from Set.eq_empty_of_forall_notMem (fun x _ => hP ⟨x⟩)]
        simp⟩
      haveI : ∀ X : TopCat, Unique ((TopCat.of P) ⟶ X) := fun X =>
        ⟨⟨TopCat.ofHom ⟨fun x => (hP ⟨x⟩).elim, continuous_of_discreteTopology⟩⟩,
         fun f => by ext x; exact (hP ⟨x⟩).elim⟩
      have hinit := Limits.IsInitial.ofUnique (TopCat.of P)
      have hFinit : Limits.IsInitial (((AlgebraicTopology.singularHomologyFunctor
            AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of P)) := by
        have h := (Limits.PreservesColimit.preserves (F :=
          ((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
            (AddCommGrpCat.of ℤ))) hinit).some
        haveI : ∀ Y : AddCommGrpCat, Unique ((((AlgebraicTopology.singularHomologyFunctor
              AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of P)) ⟶ Y) := fun Y =>
          ⟨⟨(h.desc ⟨Y, ⟨fun j => (j.as).elim, fun {j k} _ => (j.as).elim⟩⟩ :
              (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
                  (AddCommGrpCat.of ℤ)).obj (TopCat.of P)) ⟶ Y)⟩,
            fun f => h.hom_ext (fun j => (j.as).elim)⟩
        exact Limits.IsInitial.ofUnique _
      have hz := hFinit.isZero
      have hid0 : (𝟙 (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
          (AddCommGrpCat.of ℤ)).obj (TopCat.of P))) = 0 :=
        hz.eq_zero_of_src _
      have happ := congrFun (congrArg (fun m => m.hom) hid0) c
      simpa using happ
    have h2 := hc 2 (by simp [hc0])
    norm_num at h2
end HodgeAtoms
