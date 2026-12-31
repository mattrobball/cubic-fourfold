module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic

public section

open CategoryTheory MonoidalCategory

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Let T be a topological space. For n ∈ ℕ let Sing_n(T) be the set of continuous maps from
the standard topological n-simplex Δ^n to T. For A = ℤ or A = ℚ let C^n(T;A) be the group of
A-valued functions on Sing_n(T), with coboundary (δu)(τ) = ∑_{i=0}^{n+1} (-1)^i u(τ ∘ d_i),
where d_i : Δ^n → Δ^{n+1} is the affine face inclusion omitting the vertex e_i, and let
H^n(T;A) be the n-th cohomology of this cochain complex. For cochains u of degree p and v of
degree q define the Alexander-Whitney cup product (u ∪ v)(σ) = u(σ ∘ fr_{p,q}) · v(σ ∘ bk_{p,q})
for σ ∈ Sing_{p+q}(T), where fr_{p,q} : Δ^p → Δ^{p+q} and bk_{p,q} : Δ^q → Δ^{p+q} are the affine
maps with e_i ↦ e_i and e_j ↦ e_{p+j}. Then for A = ℤ and for A = ℚ the cup product of two
cocycles is a cocycle whose cohomology class depends only on the classes of the factors, so it
defines a cup product H^p(T;A) × H^q(T;A) → H^{p+q}(T;A). Let ρ_k : H^k(T;ℤ) → H^k(T;ℚ) be the
homomorphism induced by composing integral cochains with the inclusion ℤ → ℚ. Then
ρ_{p+q}(a ∪ b) = ρ_p(a) ∪ ρ_q(b) for all natural numbers p, q and all a ∈ H^p(T;ℤ), b ∈ H^q(T;ℤ).
In particular, for every c ∈ H^2(T;ℤ), ρ_4(c ∪ c) = ρ_2(c)^2, where
ρ_2(c)^2 = (1 ∪ ρ_2(c)) ∪ ρ_2(c) is the second cup power in H^4(T;ℚ) and 1 ∈ H^0(T;ℚ) is the class
of the cochain with value 1 on every singular 0-simplex. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.coefficient_cup_square"]
theorem coefficientCupSquare
    (T : Type) [TopologicalSpace T] :
    let X := TopCat.of T
    let Z := ModuleCat.of ℤ ℤ
    let Q := ModuleCat.of ℚ ℚ
    let ρ := HodgeAtoms.integralCoefficientMap X
    (∀ (p q : ℕ) (a : X.singularCohomology Z ℤ Z p) (b : X.singularCohomology Z ℤ Z q),
      ρ (p + q) (X.singularCup ℤ (λ_ Z).inv (λ_ Z).hom p q (p + q) rfl a b) =
        X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom p q (p + q) rfl (ρ p a) (ρ q b)) ∧
    (∀ c : X.singularCohomology Z ℤ Z 2,
      ρ 4 (X.singularCup ℤ (λ_ Z).inv (λ_ Z).hom 2 2 4 rfl c c) =
        (HodgeAtoms.singularCohomologyCupPower X
          (show X.singularCohomology Q ℚ Q 2 from ρ 2 c)).1 2) ∧
    (∀ a : X.singularCohomology Q ℚ Q 2,
      X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom 2 2 4 rfl a a =
        (HodgeAtoms.singularCohomologyCupPower X a).1 2) := by
  intro X Z Q ρ
  have map_cup : ∀ (p q : ℕ) (a : X.singularCohomology Z ℤ Z p)
      (b : X.singularCohomology Z ℤ Z q),
      ρ (p + q) (X.singularCup ℤ (λ_ Z).inv (λ_ Z).hom p q (p + q) rfl a b) =
        X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom p q (p + q) rfl (ρ p a) (ρ q b) := by
    let cast := Int.castRingHom ℚ
    let R := ModuleCat.restrictScalars cast
    let DZ := X.singularCochainComplex Z ℤ Z
    let DQ := X.singularCochainComplex Q ℚ Q
    let EZ := (HodgeAtoms.singularCochainULiftIso ℤ X).1
    let EQ := (HodgeAtoms.singularCochainULiftIso ℚ X).1
    let G := HodgeAtoms.singularCoefficientChange cast X
    let F : DZ ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj DQ :=
      EZ.inv ≫ G.1.1 ≫ (R.mapHomologicalComplex (ComplexShape.up ℕ)).map EQ.hom
    let liftCycle (n : ℕ) (z : DZ.cycles n) : DQ.cycles n :=
      ((DQ.sc n).mapCyclesIso R).hom (HomologicalComplex.cyclesMap F n z)
    have incl_cycle (n : ℕ) (z : DZ.cycles n) :
        DQ.iCycles n (liftCycle n z) = (F.f n).hom (DZ.iCycles n z) :=
      (congrArg (fun f => f (HomologicalComplex.cyclesMap F n z))
        (ShortComplex.mapCyclesIso_hom_iCycles (DQ.sc n) R)).trans
        (congrArg (fun f => f z) (HomologicalComplex.cyclesMap_i F n))
    have class_cycle (n : ℕ) (z : DZ.cycles n) :
        ρ n (DZ.homologyπ n z) = DQ.homologyπ n (liftCycle n z) := by
      let S := DQ.sc n
      have comparison : (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom =
          (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
        let h := S.homologyData.left
        rw [h.mapHomologyIso_eq R, h.mapCyclesIso_eq R]
        change (S.map R).homologyπ ≫ ((h.map R).homologyIso.hom ≫
            R.map h.homologyIso.inv) =
          ((h.map R).cyclesIso.hom ≫ R.map h.cyclesIso.inv) ≫ R.map S.homologyπ
        have compare_π : (h.map R).π ≫ R.map h.homologyIso.inv =
            R.map h.cyclesIso.inv ≫ R.map S.homologyπ := by
          change R.map h.π ≫ R.map h.homologyIso.inv = R.map h.cyclesIso.inv ≫ R.map S.homologyπ
          rw [← R.map_comp, ← R.map_comp, h.π_comp_homologyIso_inv]
        refine (ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc
          (S.map R) (h.map R) (R.map h.homologyIso.inv)).trans ?_
        exact (congrArg ((h.map R).cyclesIso.hom ≫ ·) compare_π).trans
          (Category.assoc _ _ _).symm
      change ((HomologicalComplex.homologyMap F n ≫ (S.mapHomologyIso R).hom)
        (DZ.homologyπ n z)) = _
      have naturality := congrArg (fun f => f z) (HomologicalComplex.homologyπ_naturality F n)
      exact (congrArg (S.mapHomologyIso R).hom.hom naturality).trans
        (congrArg (fun f => f (HomologicalComplex.cyclesMap F n z)) comparison)
    let K := TopCat.toSSet.obj X
    have eval_cast (n : ℕ) (f : (K.chainComplex Z).X n ⟶ Z)
        (σ : K.obj (Opposite.op (SimplexCategory.mk n))) :
        (SSet.ιChainComplex (R := Q) K σ ≫ ((F.f n).hom f :
          (K.chainComplex Q).X n ⟶ Q)).hom 1 =
          cast ((SSet.ιChainComplex (R := Z) K σ ≫ f).hom 1) := by
      let lifted := (EZ.inv.f n).hom f
      change (SSet.ιChainComplex (R := Q) K σ ≫
        (EQ.hom.f n).hom ((G.1.1.f n).hom lifted)).hom 1 = _
      refine ((HodgeAtoms.singularCochainULiftIso ℚ X).2 n _ σ).trans ?_
      refine (G.2.1 n lifted σ).trans ?_
      have inv_hom : (EZ.hom.f n).hom lifted = f :=
        congrArg (fun g => (g.f n).hom f) EZ.inv_hom_id
      have value := (HodgeAtoms.singularCochainULiftIso ℤ X).2 n lifted σ
      change (SSet.ιChainComplex (R := Z) K σ ≫ (EZ.hom.f n).hom lifted).hom 1 = _ at value
      rw [inv_hom] at value
      exact congrArg (fun x => cast x) value.symm
    intro p q a b
    obtain ⟨a, rfl⟩ := DZ.moduleCat_homologyπ_surjective p a
    obtain ⟨b, rfl⟩ := DZ.moduleCat_homologyπ_surjective q b
    let cupZ := TauCeti.ChainComplex.cupCycles ℤ (X.alexanderWhitneyDiagonal (λ_ Z).inv)
      (λ_ Z).hom p q (p + q) rfl a b
    let cupQ := TauCeti.ChainComplex.cupCycles ℚ (X.alexanderWhitneyDiagonal (λ_ Q).inv)
      (λ_ Q).hom p q (p + q) rfl (liftCycle p a) (liftCycle q b)
    have productZ : X.singularCup ℤ (λ_ Z).inv (λ_ Z).hom p q (p + q) rfl
        (DZ.homologyπ p a) (DZ.homologyπ q b) = DZ.homologyπ (p + q) cupZ :=
      TopCat.singularCup_homologyπ X ℤ (λ_ Z).inv (λ_ Z).hom p q (p + q) rfl a b
    have productQ : X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom p q (p + q) rfl
        (DQ.homologyπ p (liftCycle p a)) (DQ.homologyπ q (liftCycle q b)) =
        DQ.homologyπ (p + q) cupQ :=
      TopCat.singularCup_homologyπ X ℚ (λ_ Q).inv (λ_ Q).hom p q (p + q) rfl _ _
    rw [productZ, class_cycle, class_cycle, class_cycle, productQ]
    apply congrArg (fun z => DQ.homologyπ (p + q) z)
    apply DQ.moduleCat_iCycles_injective
    rw [incl_cycle]
    dsimp only [cupZ, cupQ, DZ, DQ]
    rw [TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.iCycles_cupCycles]
    erw [incl_cycle p a, incl_cycle q b]
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    refine (eval_cast (p + q) _ σ).trans ?_
    erw [TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℤ) X (λ_ Z).inv
      (λ_ Z).hom p q (p + q) rfl (DZ.iCycles p a) (DZ.iCycles q b) σ,
      TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℚ) X (λ_ Q).inv
        (λ_ Q).hom p q (p + q) rfl ((F.f p).hom (DZ.iCycles p a))
          ((F.f q).hom (DZ.iCycles q b)) σ]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul, map_mul]
    exact congrArg₂ (· * ·) (eval_cast p _ _).symm (eval_cast q _ _).symm
  have cup_square (a : X.singularCohomology Q ℚ Q 2) :
      X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom 2 2 4 rfl a a =
        (HodgeAtoms.singularCohomologyCupPower X a).1 2 := by
    let power := HodgeAtoms.singularCohomologyCupPower X a
    change _ = power.1 2
    rw [power.2.2.1 1, power.2.2.1 0, power.2.1]
    apply congrArg (fun x ↦ X.singularCup ℚ (λ_ Q).inv (λ_ Q).hom 2 2 4 rfl x a)
    exact (TopCat.singularCup_constSingularCocycle_left X ℚ
      (u := (λ_ Q).inv) (μ := (λ_ Q).hom)
      (e := 𝟙 _) (η := 𝟙 _) (by simp) (by simp) (zero_add 2) a).symm
  exact ⟨map_cup, fun c ↦ (map_cup 2 2 c c).trans (cup_square _), cup_square⟩

end
