module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Additive
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.degreewise_finsupp
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open HodgeAtoms.Nodes
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms.ComponentSplitting

/-- Homology of the chain sum for the actual connected components of `X(ℂ)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.chain_sum_homology_bijective"]
theorem chain_sum_homology_bijective (n : ℕ) (X : Scheme.{0})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ))
    [IsClosedImmersion i]
    [Smooth (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0))))] :
    letI : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    ∀ (r : ℕ) (C : Fin r → Set X) (hC : ∀ a, IsClopen (C a)),
    Function.Injective C →
    (∀ a, ∃ x : X, C a = connectedComponent x) →
    (∀ x : X, ∃ a, C a = connectedComponent x) →
    let XC := projectiveComplexPoints n i
    let Xa (a : Fin r) :=
      projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
    ∀ hsub : ∀ a, Xa a ⊆ XC,
    ∀ J : ∀ m : ℕ,
        (∀ a : Fin r, C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥(Xa a)) →₀ ℚ) ≃ₗ[ℚ]
          (C(Convexity.StdSimplex ℝ (Fin (m + 1)), ↥XC) →₀ ℚ),
    (∀ m a c, J m (Pi.single a c) =
      Finsupp.lmapDomain ℚ ℚ (fun σ =>
        (⟨fun p => ⟨p.val, hsub a p.property⟩,
          Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC)).comp σ) c) →
    (∀ m (x : ∀ a : Fin r, (C(Convexity.StdSimplex ℝ (Fin (m + 1 + 1)), ↥(Xa a)) →₀ ℚ)),
      degreewiseFinsupp (TopCat.of ↥XC) m
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of ↥XC)).d (m + 1) m
          ((degreewiseFinsupp (TopCat.of ↥XC) (m + 1)).symm (J (m + 1) x))) =
      J m (fun a => degreewiseFinsupp (TopCat.of ↥(Xa a)) m
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of ↥(Xa a))).d (m + 1) m
          ((degreewiseFinsupp (TopCat.of ↥(Xa a)) (m + 1)).symm (x a))))) →
    ∀ k : ℕ,
      Function.Bijective
        (DirectSum.toModule ℚ (Fin r) (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (↥XC)))
          (fun a => (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj (ModuleCat.of ℚ (ULift ℚ))).map (TopCat.ofHom (⟨fun p => ⟨p.val, hsub a p.property⟩,
                Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC)))).hom)) := by
  classical
  intro r C hC hinj hcomp hsurj
  dsimp only
  intro hsub J hsingle hdiff k
  let XC := projectiveComplexPoints n i
  let Xa (a : Fin r) :=
    projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
  let _euclidean : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  let T : TopCat := TopCat.of (↥XC)
  let S (a : Fin r) : TopCat := TopCat.of (↥(Xa a))
  let f (a : Fin r) : S a ⟶ T := TopCat.ofHom
    ⟨fun p => ⟨p.val, hsub a p.property⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let K := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
    (ModuleCat.of ℚ (ULift ℚ))
  let D (a : Fin r) := (K.obj (S a))
  have : HasBiproduct D := HasBiproduct.of_hasProduct D
  let DT := K.obj T
  let P := biproduct D
  let ePi (m : ℕ) : P.X m ≅ ModuleCat.of ℚ (∀ a, (D a).X m) :=
    (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) m).mapBiproduct D ≪≫
      ModuleCat.biproductIsoPi (fun a => (D a).X m)
  let eN (m : ℕ) : P.X m ≅ DT.X m :=
    (ePi m) ≪≫
      (LinearEquiv.piCongrRight (fun a => degreewiseFinsupp (S a) m)).toModuleIso ≪≫
      (J m).toModuleIso ≪≫ (degreewiseFinsupp T m).toModuleIso.symm
  have hproj (m : ℕ) (a : Fin r) :
      (ePi m).hom ≫ ModuleCat.ofHom (LinearMap.proj a) = (biproduct.π D a).f m := by
    rw [← ModuleCat.biproductIsoPi_inv_comp_π (fun a => (D a).X m) a]
    simp only [ePi, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Functor.mapBiproduct_hom, HomologicalComplex.eval_map]
    exact biproduct.lift_π _ _
  have hpi (a : Fin r) (m : ℕ) (x : (D a).X m) :
      (ePi m).hom ((biproduct.ι D a).f m x) = Pi.single a x := by
    funext b
    have hp := congrArg (fun g => g.hom ((biproduct.ι D a).f m x)) (hproj m b)
    change (ePi m).hom ((biproduct.ι D a).f m x) b = _ at hp
    rw [hp]
    by_cases hab : a = b
    · subst b
      have hi := congrArg (fun g : D a ⟶ D a => (g.f m).hom x) (biproduct.ι_π_self D a)
      change (biproduct.π D a).f m ((biproduct.ι D a).f m x) = x at hi
      simpa only [Pi.single_eq_same] using hi
    · have hi := congrArg (fun g : D a ⟶ D b => (g.f m).hom x) (biproduct.ι_π_ne D hab)
      change (biproduct.π D b).f m ((biproduct.ι D a).f m x) = 0 at hi
      simpa only [Pi.single_eq_of_ne (Ne.symm hab)] using hi
  have hcoord (m : ℕ) (x : P.X (m + 1)) :
      (ePi m).hom ((P.d (m + 1) m).hom x) =
        fun a => (D a).d (m + 1) m ((ePi (m + 1)).hom x a) := by
    funext a
    have hp := congrArg (fun g => g.hom ((P.d (m + 1) m).hom x)) (hproj m a)
    have hq := congrArg (fun g => g.hom x) (hproj (m + 1) a)
    change (ePi m).hom ((P.d (m + 1) m).hom x) a = _ at hp
    change (ePi (m + 1)).hom x a = _ at hq
    rw [hp, hq]
    exact (congrArg (fun g => g.hom x) ((biproduct.π D a).comm (m + 1) m)).symm
  have hdegree (a : Fin r) (m : ℕ) :
      ((K.map (f a)).f m) ≫ ModuleCat.ofHom (degreewiseFinsupp T m).toLinearMap =
        ModuleCat.ofHom (degreewiseFinsupp (S a) m).toLinearMap ≫
          ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun σ => (f a).hom.comp σ)) := by
    let U := TopCat.toSSet.obj (S a)
    have hgen (A : TopCat) (m : ℕ) (y : (TopCat.toSSet.obj A).obj
        (Opposite.op (SimplexCategory.mk m)))
        (q : ℚ) :
        degreewiseFinsupp A m
            (((TopCat.toSSet.obj A).ιChainComplex
              (R := ModuleCat.of ℚ (ULift ℚ)) (n := m) y).hom (ULift.up q)) =
          Finsupp.single (TopCat.toSSetObjEquiv A
            (Opposite.op (SimplexCategory.mk m)) y) q := by
      simp only [degreewiseFinsupp]
      erw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        SSet.chainsLinearEquivFinsupp_ιChainComplex]
      simp
    apply U.chainComplex_hom_ext
    intro y
    erw [← Category.assoc]
    have hι : U.ιChainComplex (R := ModuleCat.of ℚ (ULift ℚ)) (n := m) y ≫
        (K.map (f a)).f m =
        (TopCat.toSSet.obj T).ιChainComplex
          ((TopCat.toSSet.map (f a)).app _ y) :=
      SSet.ι_chainComplexMap_f _ _ (TopCat.toSSet.map (f a)) _ y
    erw [hι]
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun q => ?_
    change degreewiseFinsupp T m (((TopCat.toSSet.obj T).ιChainComplex
        (R := ModuleCat.of ℚ (ULift ℚ)) (n := m)
        ((TopCat.toSSet.map (f a)).app _ y)).hom q) =
      Finsupp.lmapDomain ℚ ℚ (fun σ => (f a).hom.comp σ)
        (degreewiseFinsupp (S a) m ((U.ιChainComplex
          (R := ModuleCat.of ℚ (ULift ℚ)) (n := m) y).hom q))
    rcases q with ⟨q⟩
    rw [hgen T m ((TopCat.toSSet.map (f a)).app _ y) q,
      hgen (S a) m y q, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  let α : P ≅ DT := HomologicalComplex.Hom.isoOfComponents eN (by
    intro i j hij
    obtain rfl : j + 1 = i := hij
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    apply (degreewiseFinsupp T j).injective
    symm
    dsimp [eN, LinearEquiv.toModuleIso]
    rw [LinearEquiv.apply_symm_apply]
    change J j (fun a => degreewiseFinsupp (S a) j ((ePi j).hom
      ((P.d (j + 1) j).hom x) a)) =
      degreewiseFinsupp T j ((DT.d (j + 1) j).hom
        ((degreewiseFinsupp T (j + 1)).symm
          (J (j + 1) (fun a => degreewiseFinsupp (S a) (j + 1)
            ((ePi (j + 1)).hom x a)))))
    rw [hcoord, hdiff]
    congr 1
    funext a
    change degreewiseFinsupp (S a) j ((D a).d (j + 1) j
      ((ePi (j + 1)).hom x a)) =
      degreewiseFinsupp (S a) j ((D a).d (j + 1) j
        ((degreewiseFinsupp (S a) (j + 1)).symm
          (degreewiseFinsupp (S a) (j + 1) ((ePi (j + 1)).hom x a))))
    rw [LinearEquiv.symm_apply_apply]
  )
  have hcomponent (a : Fin r) (m : ℕ) :
      (biproduct.ι D a).f m ≫ α.hom.f m = (K.map (f a)).f m := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    apply (degreewiseFinsupp T m).injective
    dsimp [α, HomologicalComplex.Hom.isoOfComponents, eN, LinearEquiv.toModuleIso]
    rw [LinearEquiv.apply_symm_apply]
    change J m (fun b => degreewiseFinsupp (S b) m
      ((ePi m).hom ((biproduct.ι D a).f m x) b)) =
        degreewiseFinsupp T m ((K.map (f a)).f m x)
    rw [hpi]
    have hps : (fun b => degreewiseFinsupp (S b) m ((Pi.single a x : ∀ b, (D b).X m) b)) =
        Pi.single a (degreewiseFinsupp (S a) m x) := by
      funext b
      by_cases hab : b = a
      · subst b
        simp
      · simp [Pi.single_eq_of_ne hab]
    rw [hps, hsingle m a]
    exact (congrArg (fun g => g.hom x) (hdegree a m)).symm
  have hα : α.hom = biproduct.desc (fun a => K.map (f a)) := by
    apply biproduct.hom_ext'
    intro a
    apply HomologicalComplex.Hom.ext
    funext m
    simpa only [HomologicalComplex.comp_f, biproduct.ι_desc] using hcomponent a m
  let H := HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) k
  let Q (a : Fin r) := H.obj (D a)
  let V := biproduct Q
  let v := biproduct.desc (fun a => H.map (K.map (f a)))
  let eDS : (⨁ a, Q a) ≃ₗ[ℚ] V :=
    (DirectSum.linearEquivFunOnFintype ℚ (Fin r) (fun a => Q a)) ≪≫ₗ
      (ModuleCat.biproductIsoPi Q).symm.toLinearEquiv
  have hV : IsIso v := by
    have hm : (H.mapBiproduct D).hom ≫ v = H.map α.hom := by
      rw [hα]
      exact biproduct.mapBiproduct_hom_desc H D (fun a => K.map (f a))
    have hm' : v = (H.mapBiproduct D).inv ≫ H.map α.hom := by
      calc
        v = (H.mapBiproduct D).inv ≫ ((H.mapBiproduct D).hom ≫ v) := by
          rw [Iso.inv_hom_id_assoc]
        _ = (H.mapBiproduct D).inv ≫ H.map α.hom := by rw [hm]
    rw [hm']
    infer_instance
  have hsum : Function.Bijective
      ((eDS.toModuleIso.hom ≫ v).hom : (⨁ a, Q a) → H.obj DT) := by
    exact ConcreteCategory.bijective_of_isIso _
  have hsingleQ (a : Fin r) :
      ModuleCat.ofHom (LinearMap.single ℚ (fun a => Q a) a) ≫
        (ModuleCat.biproductIsoPi Q).inv = biproduct.ι Q a := by
    apply biproduct.hom_ext
    intro b
    rw [Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
    by_cases hab : a = b
    · subst b
      rw [biproduct.ι_π_self]
      apply ModuleCat.hom_ext
      change (LinearMap.proj a).comp (LinearMap.single ℚ (fun a => Q a) a) = LinearMap.id
      exact LinearMap.proj_comp_single_same ℚ (fun a => Q a) a
    · rw [biproduct.ι_π_ne Q hab]
      apply ModuleCat.hom_ext
      change (LinearMap.proj b).comp (LinearMap.single ℚ (fun a => Q a) a) = 0
      exact LinearMap.proj_comp_single_ne ℚ (fun a => Q a) b a (Ne.symm hab)
  have hsum_eq : (eDS.toModuleIso.hom ≫ v).hom =
      DirectSum.toModule ℚ (Fin r) (H.obj DT)
        (fun a => (H.map (K.map (f a))).hom) := by
    apply DirectSum.linearMap_ext
    intro a
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun g => g.hom x) (hsingleQ a)
    change (ModuleCat.biproductIsoPi Q).inv (Pi.single a x) = (biproduct.ι Q a) x at hh
    change v ((ModuleCat.biproductIsoPi Q).inv
      ((DirectSum.linearEquivFunOnFintype ℚ (Fin r) (fun a => Q a))
        (DirectSum.lof ℚ (Fin r) (fun a => Q a) a x))) = _
    rw [DirectSum.linearEquivFunOnFintype_lof, hh]
    have hv := congrArg (fun g => g.hom x) (biproduct.ι_desc (fun a => H.map (K.map (f a))) a)
    change v ((biproduct.ι Q a) x) = (H.map (K.map (f a))) x at hv
    rw [hv, LinearMap.comp_apply, DirectSum.toModule_lof]
  rw [hsum_eq] at hsum
  exact hsum

end HodgeAtoms.ComponentSplitting
