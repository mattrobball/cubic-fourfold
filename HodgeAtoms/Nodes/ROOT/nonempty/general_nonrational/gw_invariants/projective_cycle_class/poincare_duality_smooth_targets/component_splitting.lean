module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.finite_comparison.kronecker_comparison.rational_chain_model.degreewise_finsupp
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.complex_points_partition_public.projectiveComplexPoints
import Mathlib.Algebra.Category.ModuleCat.Biproducts

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open HodgeAtoms.Nodes
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace HodgeAtoms.ComponentSplitting


/-- Dualize the same component chain sum, using Mathlib's linear Yoneda functor. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.cohomology_iso_of_chain_sum_equiv"]
theorem cohomology_iso_of_chain_sum_equiv (n : ℕ) (X : Scheme.{0})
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
    ∀ q : ℕ,
    let H := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
          (ModuleCat.of ℚ (ULift ℚ))).op ⋙
        HomologicalComplex.opFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) ⋙
        ((linearYoneda ℚ (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) q;
      Function.Bijective
        (LinearMap.pi fun a => (H.map (TopCat.ofHom (⟨fun p => ⟨p.val, hsub a p.property⟩,
                Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC))).op).hom) := by
  classical
  intro r C hC hinj hcomp hsurj
  dsimp only
  intro hsub J hsingle hdiff q
  have hshape : (ComplexShape.down ℕ).symm = ComplexShape.up ℕ := by
    ext i j
    rfl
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
  let F0 := HomologicalComplex.opFunctor (ModuleCat ℚ) (ComplexShape.down ℕ)
  let F1 := ((linearYoneda ℚ (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).mapHomologicalComplex
    ((ComplexShape.down ℕ).symm)
  let F2 := HomologicalComplex.homologyFunctor (ModuleCat ℚ) ((ComplexShape.down ℕ).symm) q
  let G := F0 ⋙ F1 ⋙ F2
  have hF0 : F0.Additive := HomologicalComplex.opFunctor_additive
  have hF1 : F1.Additive := by infer_instance
  have hF2 : F2.Additive := by infer_instance
  have hG : G.Additive := by
    constructor
    intro A B f g
    change F2.map (F1.map (F0.map (f + g))) =
      F2.map (F1.map (F0.map f)) + F2.map (F1.map (F0.map g))
    rw [hF0.map_add, hF1.map_add, hF2.map_add]
  let Dopp := fun a : Fin r => Opposite.op (D a)
  let b := biproduct.bicone D
  let e := Discrete.opposite (Fin r)
  let s := b.toCocone.op
  let t := b.toCone.op
  have hlim : IsLimit (s.whisker e.symm.functor) :=
    ((biproduct.isBilimit D).isColimit.op).whiskerEquivalence e.symm
  have hcolim : IsColimit (t.whisker e.symm.functor) :=
    ((biproduct.isBilimit D).isLimit.op).whiskerEquivalence e.symm
  let dIso : e.symm.functor ⋙ (Discrete.functor D).op ≅ Discrete.functor Dopp :=
    Discrete.natIso fun a => Iso.refl _
  let bopp : Bicone Dopp := {
    pt := Opposite.op P
    π := fun a => Quiver.Hom.op (b.ι a)
    ι := fun a => Quiver.Hom.op (b.π a)
    ι_π := by
      intro a a2
      by_cases h : a = a2
      · subst a2
        simp [Dopp, ← op_comp]
      · rw [← op_comp, bicone_ι_π_ne b (Ne.symm h)]
        simp [h, Dopp]
  }
  have hclim :
      IsLimit ((Cone.postcompose dIso.hom).obj (s.whisker e.symm.functor)) :=
    (IsLimit.postcomposeHomEquiv dIso (s.whisker e.symm.functor)).symm hlim
  have hcone :
      ((Cone.postcompose dIso.hom).obj (s.whisker e.symm.functor)) ≅ bopp.toCone :=
    Cone.ext (Iso.refl _)
      (by intro a; cases a with | mk i => rfl)
  have hclim' : IsLimit bopp.toCone := IsLimit.ofIsoLimit hclim hcone
  have hcoclim :
      IsColimit ((Cocone.precompose dIso.symm.hom).obj (t.whisker e.symm.functor)) :=
    (IsColimit.precomposeHomEquiv dIso.symm (t.whisker e.symm.functor)).symm hcolim
  have hcocone :
      ((Cocone.precompose dIso.symm.hom).obj (t.whisker e.symm.functor)) ≅ bopp.toCocone :=
    Cocone.ext (Iso.refl _)
      (by intro a; cases a with | mk i => rfl)
  have hcoclim' : IsColimit bopp.toCocone := IsColimit.ofIsoColimit hcoclim hcocone
  have hb : bopp.IsBilimit := ⟨hclim', hcoclim'⟩
  have hmap : ∀ [G.Additive], (G.mapBicone bopp).IsBilimit := by
    intro instG
    exact isBilimitOfPreserves G hb
  have hbMap : (G.mapBicone bopp).IsBilimit := @hmap hG
  let Q := fun a : Fin r => G.obj (Opposite.op (D a))
  let δ0 := hbMap.isLimit.conePointUniqueUpToIso (biproduct.isLimit Q)
  have hpt : (G.mapBicone bopp).toCone.pt = G.obj (Opposite.op P) := by
    simp [bopp]
  have hpt' : (biproduct.bicone Q).toCone.pt = biproduct Q := by
    simp
  let δ := (eqToIso hpt.symm) ≪≫ δ0 ≪≫ (eqToIso hpt')
  let γ : G.obj (Opposite.op P) ≅ ModuleCat.of ℚ (∀ a, Q a) :=
    δ ≪≫ ModuleCat.biproductIsoPi Q
  have hpi (a : Fin r) :
      (ModuleCat.biproductIsoPi Q).hom ≫ ModuleCat.ofHom (LinearMap.proj a) =
        biproduct.π Q a := by
    calc
      (ModuleCat.biproductIsoPi Q).hom ≫ ModuleCat.ofHom (LinearMap.proj a) =
          (ModuleCat.biproductIsoPi Q).hom ≫
            ((ModuleCat.biproductIsoPi Q).inv ≫ biproduct.π Q a) := by
              rw [ModuleCat.biproductIsoPi_inv_comp_π]
      _ = biproduct.π Q a := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hγ (a : Fin r) :
      γ.hom ≫ ModuleCat.ofHom (LinearMap.proj a) = G.map (bopp.π a) := by
    calc
      γ.hom ≫ ModuleCat.ofHom (LinearMap.proj a) =
          δ.hom ≫ ((ModuleCat.biproductIsoPi Q).hom ≫
            ModuleCat.ofHom (LinearMap.proj a)) := by
              simp only [γ, Iso.trans_hom, Category.assoc]
      _ = δ.hom ≫ biproduct.π Q a := by rw [hpi]
      _ = G.map (bopp.π a) := by
        dsimp [δ]
        simp only [Category.assoc]
        exact IsLimit.conePointUniqueUpToIso_hom_comp hbMap.isLimit
          (biproduct.isLimit Q) (Discrete.mk a)
  have hopcomp (a : Fin r) :
      α.hom.op ≫ bopp.π a = (K.map (f a)).op := by
    change α.hom.op ≫ (biproduct.ι D a).op = _
    rw [← op_comp, hα]
    simp
  let τ := G.map α.hom.op ≫ γ.hom
  have hcoord (a : Fin r) :
      τ ≫ ModuleCat.ofHom (LinearMap.proj a) = G.map ((K.map (f a)).op) := by
    dsimp [τ]
    calc
      _ = G.map α.hom.op ≫ (γ.hom ≫ ModuleCat.ofHom (LinearMap.proj a)) := by
        exact Category.assoc _ _ _
      _ = G.map α.hom.op ≫ G.map (bopp.π a) := by rw [hγ]
      _ = G.map (α.hom.op ≫ bopp.π a) := by rw [← Functor.map_comp]
      _ = G.map ((K.map (f a)).op) := by rw [hopcomp]
  have hτ :
      τ.hom = LinearMap.pi fun a => (G.map ((K.map (f a)).op)).hom := by
    apply LinearMap.ext
    intro x
    funext a
    have hh := congrArg (fun g => g.hom x) (hcoord a)
    simpa using hh
  have hτbij : Function.Bijective τ.hom := by
    have : IsIso τ := by dsimp [τ]; infer_instance
    exact ConcreteCategory.bijective_of_isIso τ
  have hGoal : Function.Bijective
      (LinearMap.pi fun a => (G.map ((K.map (f a)).op)).hom) := by
    rw [← hτ]
    exact hτbij
  change Function.Bijective
    (LinearMap.pi fun a => (G.map ((K.map (f a)).op)).hom)
  exact hGoal

/-- Transport component restriction from the dual `ULift ℚ` chain complex to
singular cohomology (Tau Ceti `singularCohomologyFunctor`) with `ℚ` coefficients through the canonical coefficient equivalence. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.betti_restriction_product"]
theorem betti_restriction_product (n : ℕ) (X : Scheme.{0})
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
    ∀ q : ℕ,
    let H := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)).obj
          (ModuleCat.of ℚ (ULift ℚ))).op ⋙
        HomologicalComplex.opFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) ⋙
        ((linearYoneda ℚ (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).mapHomologicalComplex
          (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) q;
      Function.Bijective
        (LinearMap.pi fun a => (H.map (TopCat.ofHom (⟨fun p => ⟨p.val, hsub a p.property⟩,
                Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC))).op).hom) →
      Function.Bijective
        (LinearMap.pi fun a =>
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q).map (TopCat.ofHom (⟨fun p => ⟨p.val, hsub a p.property⟩,
                Continuous.subtype_mk continuous_subtype_val _⟩ : C(↥(Xa a), ↥XC))).op).hom) := by
  classical
  intro r C hC hinj hcomp hsurj
  dsimp only
  let _euclidean : TopologicalSpace (Projectivization ℂ (Fin (n + 1) → ℂ)) :=
    TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
  intro hsub q hbij
  let XC := projectiveComplexPoints n i
  let Xa (a : Fin r) :=
    projectiveComplexPoints n (Scheme.Opens.ι ⟨C a, (hC a).isOpen⟩ ≫ i)
  let T : TopCat := TopCat.of (↥XC)
  let S (a : Fin r) : TopCat := TopCat.of (↥(Xa a))
  let f (a : Fin r) : S a ⟶ T := TopCat.ofHom
    ⟨fun p => ⟨p.val, hsub a p.property⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  let SCC := AlgebraicTopology.singularChainComplexFunctor (ModuleCat ℚ)
  let G := HomologicalComplex.opFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) ⋙
    ((linearYoneda ℚ (ModuleCat ℚ)).obj (ModuleCat.of ℚ ℚ)).mapHomologicalComplex
      (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) q
  let HUL := (SCC.obj (ModuleCat.of ℚ (ULift ℚ))).op ⋙ G
  let HQ := TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q
  let e := (ULift.moduleEquiv (R := ℚ) (M := ℚ)).symm.toModuleIso
  let α := SCC.mapIso e
  let θNat := Functor.isoWhiskerRight (NatIso.op α) G
  let θ (Y : TopCat) : HUL.obj (Opposite.op Y) ≅ HQ.obj (Opposite.op Y) :=
    θNat.app (Opposite.op Y)
  have hnat (a : Fin r) :
      HUL.map (f a).op ≫ (θ (S a)).hom =
        (θ T).hom ≫ HQ.map (f a).op :=
    θNat.hom.naturality (f a).op
  let gUL : HUL.obj (Opposite.op T) →ₗ[ℚ] (∀ a, HUL.obj (Opposite.op (S a))) :=
    LinearMap.pi fun a => (HUL.map (f a).op).hom
  let gQ : HQ.obj (Opposite.op T) →ₗ[ℚ] (∀ a, HQ.obj (Opposite.op (S a))) :=
    LinearMap.pi fun a => (HQ.map (f a).op).hom
  let eT : HUL.obj (Opposite.op T) →ₗ[ℚ] HQ.obj (Opposite.op T) :=
    (θ T).hom.hom
  let eTinv : HQ.obj (Opposite.op T) →ₗ[ℚ] HUL.obj (Opposite.op T) :=
    (θ T).inv.hom
  let eComp (a : Fin r) : HUL.obj (Opposite.op (S a)) ≃ₗ[ℚ]
      HQ.obj (Opposite.op (S a)) :=
    LinearEquiv.ofBijective ((θ (S a)).hom.hom)
      (ConcreteCategory.bijective_of_isIso ((θ (S a)).hom))
  let ePi : (∀ a, HUL.obj (Opposite.op (S a))) ≃ₗ[ℚ]
      (∀ a, HQ.obj (Opposite.op (S a))) := LinearEquiv.piCongrRight eComp
  have hleft (x : HQ.obj (Opposite.op T)) : eT (eTinv x) = x := by
    have hx := congrArg (fun g => g.hom x) (θ T).inv_hom_id
    change (θ T).hom.hom ((θ T).inv.hom x) = x
    exact hx
  have hinvbij : Function.Bijective eTinv :=
    ConcreteCategory.bijective_of_isIso ((θ T).inv)
  have ePiBij : Function.Bijective ePi := ePi.bijective
  have hsq (x : HUL.obj (Opposite.op T)) : ePi (gUL x) = gQ (eT x) := by
    funext a
    have ha := congrArg (fun g => g.hom x) (hnat a)
    change (eComp a) ((HUL.map (f a).op).hom x) =
      (HQ.map (f a).op).hom ((θ T).hom.hom x)
    exact ha
  change Function.Bijective gQ
  constructor
  · intro x y hxy
    apply hinvbij.1
    apply hbij.1
    apply ePiBij.1
    calc
      ePi (gUL (eTinv x)) = gQ (eT (eTinv x)) := hsq _
      _ = gQ x := by rw [hleft]
      _ = gQ y := hxy
      _ = ePi (gUL (eTinv y)) := by rw [hsq, hleft]
  · intro y
    obtain ⟨z, hz⟩ := ePiBij.2 y
    obtain ⟨x, hx⟩ := hbij.2 z
    refine ⟨eT x, ?_⟩
    calc
      gQ (eT x) = ePi (gUL x) := (hsq x).symm
      _ = ePi z := by rw [hx]
      _ = y := hz


end HodgeAtoms.ComponentSplitting
