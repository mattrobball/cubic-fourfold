module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import Mathlib.RingTheory.Ideal.Lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceChartCoefficientModule
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.def.stack_layer.proper_space_hom
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

/-- Given a proper closed-fibre curve, a flat thickened curve, and one global lift,
the set of global lifts carries an additive torsor structure under the degree-zero
coefficient cohomology satisfying the fixed-source global lift torsor action law. -/
@[blueprint "fixed_source_global_lift_torsor_exists"]
theorem exists_fixedSourceGlobalLiftTorsor
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (b' : T' ⟶ S) (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (proper : IsProperHom π.hom) (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (hne : Nonempty {g : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}) :
    ∃ torsor : AddTorsor
        (Sheaf.H ((SheafOfModules.toSheaf (O X)).obj
          (fixedSourceChartCoefficientModule i b' q X π f hf)) 0)
        {g : X' ⟶ AlgSpace.ofScheme.obj Y //
          j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'},
      fixedSourceGlobalLiftTorsorActionLaw i hi b' q j π π' square f hf torsor := by
  classical
  obtain ⟨g₀⟩ := hne
  let globalLifts := fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
    i hi b' q j π π' square proper flat f hf
  obtain ⟨-, htor⟩ := globalLifts
  obtain ⟨torsor, hlaw0⟩ := htor g₀
  refine ⟨torsor, ?_⟩
  rw [fixedSourceGlobalLiftTorsorActionLaw_iff]
  intro Lift p X₀ X₁ f₀ j₀ hj L restrictLifts asOver F toSections G ChartsX P e hact g D V
  let P0 := HodgeAtoms.Stack.canonicalDerivationPseudoTorsor i hi b' q j π π' square flat f hf
  let e0 : P0.sheaf = L :=
    HodgeAtoms.Stack.canonicalDerivationPseudoTorsor_sheaf i hi b' q j π π' square flat f hf
  have cast_map {Q R : Sheaf (Et X) (Type (u + 1))} (h : Q = R)
      {U V : (Charts X)ᵒᵖ} (r : U ⟶ V) (t : Q.obj.obj U) :
      Equiv.cast (congrArg (fun S : Sheaf (Et X) (Type (u + 1)) =>
          S.obj.obj V) h) (Q.obj.map r t) =
        R.obj.map r (Equiv.cast (congrArg (fun S : Sheaf (Et X) (Type (u + 1)) =>
          S.obj.obj U) h) t) := by
    cases h
    rfl
  have appLE_eq_of_map_eq {X₀ X₁ : Scheme.{u}} {f₁ f₂ : X₀ ⟶ X₁} (h : f₁ = f₂)
      (U : X₁.Opens) (V : X₀.Opens) (h₁ : V ≤ f₁ ⁻¹ᵁ U) (h₂ : V ≤ f₂ ⁻¹ᵁ U) :
      f₁.appLE U V h₁ = f₂.appLE U V h₂ := by
    cases h
    rfl
  have appLE_irrel {X₀ X₁ : Scheme.{u}} (f₀ : X₀ ⟶ X₁) (U : X₁.Opens) (V : X₀.Opens)
      (h₁ h₂ : V ≤ f₀ ⁻¹ᵁ U) : f₀.appLE U V h₁ = f₀.appLE U V h₂ := by
    rw [Subsingleton.elim h₁ h₂]
  have hQ0 : isAffineChartDerivationAction i hi b' q j π π' square f hf P0 e0 :=
    affineChartSquareZeroLiftAction_chartFormula i hi b' q j π π' square flat f hf
  have affine_chart_law :
      ∀ (Q : HodgeAtoms.PseudoTorsor G) (eQ : Q.sheaf = L),
        isAffineChartDerivationAction i hi b' q j π π' square f hf Q eQ →
        ∀ (A : Charts X), IsAffine A.U → ∀ (VY : Y.Opens), IsAffineOpen VY →
          ⊤ ≤ schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom) ⁻¹ᵁ VY →
          ∀ (z : G.obj.obj (op A)) (s : L.obj.obj (op A)),
          (let toLocal := Equiv.cast (congrArg (fun Q₀ : Sheaf (Et X) (Type (u + 1)) =>
            Q₀.obj.obj (op A)) eQ)
           toLocal (z • toLocal.symm s)) =
          (let toLocal0 := Equiv.cast (congrArg (fun Q₀ : Sheaf (Et X) (Type (u + 1)) =>
            Q₀.obj.obj (op A)) e0)
           toLocal0 (z • toLocal0.symm s)) := by
    intro Q eQ hQ A hAaff VY hVY himg z s
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let v' := invariance.choose_spec.choose_spec.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    let A' := lift.functor.obj A
    let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
    let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
    let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
    let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let I := i.ker.comap πA'
    let asScheme (l : L.obj.obj (op A)) :=
      AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
    let toLocalQ := Equiv.cast (congrArg (fun Q₀ : Sheaf (Et X) (Type (u + 1)) =>
      Q₀.obj.obj (op A)) eQ)
    let toLocal0A := Equiv.cast (congrArg (fun Q₀ : Sheaf (Et X) (Type (u + 1)) =>
      Q₀.obj.obj (op A)) e0)
    let egrp := abelianSheafToGrpSheafObjEquiv F (op A)
    let D : F.obj.obj (op A) := (egrp.symm z).toAdd
    have hz : egrp (.ofAdd D) = z := by
      dsimp only [D]
      exact egrp.apply_symm_apply z
    change toLocalQ (z • toLocalQ.symm s) = toLocal0A (z • toLocal0A.symm s)
    rw [show z = egrp (.ofAdd D) from hz.symm]
    let sQ := toLocalQ.symm s
    let s0 := toLocal0A.symm s
    change toLocalQ (egrp (.ofAdd D) • sQ) = toLocal0A (egrp (.ofAdd D) • s0)
    have hbase_scheme : asScheme (toLocalQ sQ) = asScheme (toLocal0A s0) := by
      have hQc : toLocalQ sQ = s := Equiv.apply_symm_apply toLocalQ s
      have h0c : toLocal0A s0 = s := Equiv.apply_symm_apply toLocal0A s
      rw [hQc, h0c]
    have hQAraw := hQ A hAaff
    dsimp only at hQAraw
    obtain ⟨_, hQAcond⟩ := hQAraw
    have hQ0Araw := hQ0 A hAaff
    dsimp only at hQ0Araw
    obtain ⟨_, hQ0Acond⟩ := hQ0Araw
    obtain ⟨hpbA, hsqzA, hkerA, hofA, htoA⟩ :=
      localLift_chartCompatibility i hi b' q j π π' square f hf A
    let η := (Scheme.Modules.pullbackPushforwardAdjunction jA).unit.app I.sheaf
    haveI : IsIso η := squareZero_unit_isIso jA hsqzA I hkerA
    let g₁ := asScheme (toLocalQ (egrp (.ofAdd D) • sQ))
    let g₀ := asScheme (toLocal0A (egrp (.ofAdd D) • s0))
    have h₁ : ⊤ ≤ g₁ ⁻¹ᵁ VY := by
      obtain ⟨_, hg', _, _, _⟩ := hQAcond sQ D VY himg 0
      exact hg'
    have h₂ : ⊤ ≤ g₀ ⁻¹ᵁ VY := by
      obtain ⟨_, hg', _, _, _⟩ := hQ0Acond s0 D VY himg 0
      exact hg'
    have happ_eq : ∀ a : Γ(Y, VY), g₁.appLE VY ⊤ h₁ a = g₀.appLE VY ⊤ h₂ a := by
      intro a
      obtain ⟨hg₁, hg₁', k₁, happ₁, hunit₁⟩ := hQAcond sQ D VY himg a
      obtain ⟨hg₂, hg₂', k₂, happ₂, hunit₂⟩ := hQ0Acond s0 D VY himg a
      have hk : k₁ = k₂ := by
        have hηapp : IsIso (η.app ⊤) :=
          (Scheme.Modules.Hom.isIso_iff_isIso_app (φ := η)).mp inferInstance ⊤
        have hηinj : Function.Injective (η.app ⊤) :=
          (ConcreteCategory.bijective_of_isIso (η.app ⊤)).1
        exact hηinj (hunit₁.trans hunit₂.symm)
      have hbaseapp : (asScheme (toLocalQ sQ)).appLE VY ⊤ hg₁ a =
          (asScheme (toLocal0A s0)).appLE VY ⊤ hg₂ a := by
        have hle := appLE_eq_of_map_eq hbase_scheme VY ⊤ hg₁ hg₂
        exact congrArg (fun m => m a) hle
      have hsel₁ : g₁.appLE VY ⊤ h₁ = g₁.appLE VY ⊤ hg₁' :=
        appLE_irrel g₁ VY ⊤ h₁ hg₁'
      have hsel₂ : g₀.appLE VY ⊤ h₂ = g₀.appLE VY ⊤ hg₂' :=
        appLE_irrel g₀ VY ⊤ h₂ hg₂'
      calc
        g₁.appLE VY ⊤ h₁ a
            = g₁.appLE VY ⊤ hg₁' a := congrArg (fun m => m a) hsel₁
        _ = (asScheme (toLocalQ sQ)).appLE VY ⊤ hg₁ a +
                (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k₁) := happ₁
        _ = (asScheme (toLocal0A s0)).appLE VY ⊤ hg₂ a +
                (show Γ(A'.U, ⊤) from I.sheafι.app ⊤ k₂) := by
              rw [hbaseapp, hk]
        _ = g₀.appLE VY ⊤ hg₂' a := happ₂.symm
        _ = g₀.appLE VY ⊤ h₂ a := (congrArg (fun m => m a) hsel₂).symm
    have hscheme : g₁ = g₀ := by
      have hring : g₁.appLE VY ⊤ h₁ = g₀.appLE VY ⊤ h₂ := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro a
        exact happ_eq a
      calc
        g₁ = A'.U.toSpecΓ ≫ Spec.map (g₁.appLE VY ⊤ h₁) ≫ hVY.fromSpec :=
              (AlgebraicGeometry.Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec g₁ hVY h₁).symm
        _ = A'.U.toSpecΓ ≫ Spec.map (g₀.appLE VY ⊤ h₂) ≫ hVY.fromSpec := by rw [hring]
        _ = g₀ :=
              AlgebraicGeometry.Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec g₀ hVY h₂
    have hinj : Function.Injective asScheme := by
      intro l₁ l₂ h
      have he := congrArg AlgSpace.ofScheme.map h
      dsimp only [asScheme] at he
      rw [Functor.map_preimage, Functor.map_preimage] at he
      exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi A'.chart.inv).mp he))
    exact hinj hscheme
  have hact_eq : ∀ (U : (Charts X)ᵒᵖ) (z : G.obj.obj U) (s : L.obj.obj U),
      (Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
        Q.obj.obj U) e)) (z • (Equiv.cast (congrArg
          (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj U) e)).symm s) =
      (Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
        Q.obj.obj U) e0)) (z • (Equiv.cast (congrArg
          (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj U) e0)).symm s) := by
    intro U z s
    let A := U.unop
    let toLocalA := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj U) e)
    let toLocal0A := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj U) e0)
    change toLocalA (z • toLocalA.symm s) = toLocal0A (z • toLocal0A.symm s)
    let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let ι := {W : A.U.affineOpens // ∃ V : Y.affineOpens,
      (W : A.U.Opens) ≤ fA ⁻¹ᵁ (V : Y.Opens)}
    let Vof (q : ι) : Y.affineOpens := Classical.choose q.2
    have hVof (q : ι) : (q.1 : A.U.Opens) ≤ fA ⁻¹ᵁ (Vof q : Y.Opens) :=
      Classical.choose_spec q.2
    let ψ : ∀ q : ι, AlgSpace.ofScheme.obj ((q.1 : A.U.Opens).toScheme) ⟶ A.object.V :=
      fun q => AlgSpace.ofScheme.map (q.1 : A.U.Opens).ι ≫ A.chart.inv
    have hψ : ∀ q : ι, IsEtaleSpaceHom (ψ q) := by
      intro q
      refine isEtaleSpaceHom_comp _ _ ?_ ?_
      · exact (schemeYoneda_morphism_isEtale_iff A.U _ (q.1 : A.U.Opens).ι).1 inferInstance
      · exact iso_isEtaleSpaceHom A.chart.symm
    let B : ι → Charts X := fun q =>
      { object := etaleRestrict A.object (ψ q) (hψ q)
        U := (q.1 : A.U.Opens).toScheme
        chart := Iso.refl _ }
    let fB : ∀ q : ι, B q ⟶ A := fun q =>
      InducedCategory.homMk (etaleRestrictHom A.object (ψ q) (hψ q))
    have hBaff : ∀ q : ι, IsAffine (B q).U := fun q => (q.1).2
    have hBimg : ∀ q : ι,
        ⊤ ≤ schemeChartToBase (B q) (HodgeAtoms.Stack.ofPresheafHom f.hom) ⁻¹ᵁ
          (Vof q : Y.Opens) := by
      intro q
      let comp := chartRealizationRestrictionBaseCompatibility (ofAlgSpace X).toSchPseudofunctor Y
        (op A) (op (B q)) (fB q).op (HodgeAtoms.Stack.ofPresheafHom f.hom)
      have hcomp_eq : ((B q).chart.inv ≫ (fB q).hom.φ ≫ A.chart.hom) =
          AlgSpace.ofScheme.map (q.1 : A.U.Opens).ι := by
        have hφf : (fB q).hom.φ = ψ q := by
          dsimp only [fB]
          exact etaleRestrictHom_φ A.object (ψ q) (hψ q)
        have hchartB : (B q).chart.inv = 𝟙 (AlgSpace.ofScheme.obj
            ((q.1 : A.U.Opens).toScheme)) := by
          dsimp only [B]
          rfl
        rw [hφf, hchartB, Category.id_comp]
        dsimp only [ψ]
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hcomp' : (q.1 : A.U.Opens).ι ≫ fA =
          schemeChartToBase (B q) (HodgeAtoms.Stack.ofPresheafHom f.hom) := by
        simpa only [Quiver.Hom.unop_op, hcomp_eq, AlgSpace.ofScheme.preimage_map] using comp
      rw [← hcomp']
      intro x _
      have hxW : (q.1 : A.U.Opens).ι x ∈ (q.1 : A.U.Opens) := by
        change x.val ∈ (q.1 : A.U.Opens)
        exact x.property
      exact hVof q hxW
    let S : Sieve A := Sieve.ofArrows B fB
    have hS : S ∈ schemeObjectSite (ofAlgSpace X).toSchPseudofunctor A := by
      let IF : (Charts X) ⥤ AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
        inducedFunctor (fun A : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => A.object)
      change Sieve.generate (Presieve.ofArrows B fB) ∈
        (Precoverage.comap IF (etalePrecoverage (ofAlgSpace X).toSchPseudofunctor)).toGrothendieck A
      apply Precoverage.generate_mem_toGrothendieck
      rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, etalePrecoverage_mem_iff]
      constructor
      · intro W g hg
        induction hg with
        | mk q =>
          change IsEtaleSpaceHom (EtaleSiteHom.φ (etaleRestrictHom A.object (ψ q) (hψ q)))
          rw [etaleRestrictHom_φ]
          exact hψ q
      · intro x
        let xU : Points ((AlgSpace.ofScheme.obj A.U).obj) :=
          Points.map A.chart.hom.hom x
        obtain ⟨a, ha⟩ := Points.exists_rep xU
        obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
        letI : Field K := hK.toField
        have hsubK : Subsingleton (PrimeSpectrum K) := by
          refine ⟨fun p q => ?_⟩
          have hmem : ∀ (p : PrimeSpectrum K) (y : K), y ∈ p.asIdeal ↔ y = 0 := by
            intro p y
            constructor
            · intro hy
              by_contra hy0
              have h1 : (1 : K) ∈ p.asIdeal := by
                have hmul : y⁻¹ * y ∈ p.asIdeal := p.asIdeal.mul_mem_left y⁻¹ hy
                rwa [inv_mul_cancel₀ hy0] at hmul
              have htop : p.asIdeal = ⊤ := by
                rw [Ideal.eq_top_iff_one]
                exact h1
              exact p.isPrime.ne_top htop
            · intro hy
              rw [hy]
              exact p.asIdeal.zero_mem
          exact PrimeSpectrum.ext (Ideal.ext fun y => (hmem p y).trans (hmem q y).symm)
        let x' : Spec (CommRingCat.of K) ⟶ A.U := eS.inv ≫ a.x
        let zA : A.U := x' (IsLocalRing.closedPoint K)
        have hxa : Points.mk a = Points.mk (F := (AlgSpace.ofScheme.obj A.U).obj)
            ⟨Spec (CommRingCat.of K), IsSpecOfField.ofSpec (CommRingCat.of K)
              (Field.toIsField K), x'⟩ := by
          apply Points.sound
          refine ⟨Spec (CommRingCat.of K), IsSpecOfField.ofSpec (CommRingCat.of K)
            (Field.toIsField K), eS.inv, 𝟙 _, ?_⟩
          change eS.inv ≫ a.x = x'
          rfl
        obtain ⟨V, hVaff, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
          (x := fA zA) (U := (⊤ : Y.Opens)) trivial
        let Vaff : Y.affineOpens := ⟨V, hVaff⟩
        obtain ⟨W, hWaff, hzW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
          (x := zA) (U := fA ⁻¹ᵁ V) hzV
        let Waff : A.U.affineOpens := ⟨W, hWaff⟩
        let q : ι := ⟨Waff, ⟨Vaff, hWsub⟩⟩
        have hrange : Set.range x' ⊆ Set.range (W : A.U.Opens).ι := by
          rintro _ ⟨t, rfl⟩
          have ht : t = IsLocalRing.closedPoint K := by
            exact Subsingleton.elim (α := PrimeSpectrum K) t (IsLocalRing.closedPoint K)
          rw [ht, Scheme.Opens.range_ι]
          exact hzW
        let x'' : Spec (CommRingCat.of K) ⟶ (W : A.U.Opens).toScheme :=
          IsOpenImmersion.lift (W : A.U.Opens).ι x' hrange
        have hx'' : x'' ≫ (W : A.U.Opens).ι = x' :=
          IsOpenImmersion.lift_fac _ _ _
        let b : FieldPoint (yoneda.obj ((W : A.U.Opens).toScheme)) :=
          ⟨Spec (CommRingCat.of K), IsSpecOfField.ofSpec (CommRingCat.of K)
            (Field.toIsField K), x''⟩
        refine ⟨(B q).object, IF.map (fB q), Presieve.ofArrows.mk q,
          show Points ((B q).object.V.obj) from Points.mk b, ?_⟩
        have hφ : EtaleSiteHom.φ (IF.map (fB q)) = ψ q := by
          change EtaleSiteHom.φ (fB q).hom = ψ q
          dsimp only [fB]
          exact etaleRestrictHom_φ A.object (ψ q) (hψ q)
        change Points.map (EtaleSiteHom.φ (IF.map (fB q))).hom
          (Points.mk b) = x
        rw [hφ]
        have hψhom : (ψ q).hom =
            (AlgSpace.ofScheme.map (W : A.U.Opens).ι).hom ≫ A.chart.inv.hom := rfl
        rw [hψhom, pointsMap_comp]
        have hstep1 : Points.map (AlgSpace.ofScheme.map (W : A.U.Opens).ι).hom
              (Points.mk b) =
            Points.mk (F := (AlgSpace.ofScheme.obj A.U).obj)
              ⟨Spec (CommRingCat.of K), IsSpecOfField.ofSpec (CommRingCat.of K)
                (Field.toIsField K), x'⟩ := by
          rw [AlgSpace.ofScheme_map_hom]
          change Points.map (yoneda.map (W : A.U.Opens).ι) (Points.mk b) = _
          rw [Points.map_mk]
          dsimp only [b]
          have hya : (yoneda.map (W : A.U.Opens).ι).app
              (op (Spec (CommRingCat.of K))) x'' = x' := by
            rw [yoneda_map_app, TypeCat.ofHom_apply]
            exact hx''
          rw [hya]
          rfl
        rw [hstep1]
        have hx'eqU : Points.mk (F := (AlgSpace.ofScheme.obj A.U).obj)
            ⟨Spec (CommRingCat.of K), IsSpecOfField.ofSpec (CommRingCat.of K)
              (Field.toIsField K), x'⟩ = xU := hxa.symm.trans ha
        rw [hx'eqU]
        have hid : A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 A.object.V.obj :=
          congrArg (fun m : A.object.V ⟶ A.object.V => m.hom) A.chart.hom_inv_id
        change Points.map A.chart.inv.hom (Points.map A.chart.hom.hom x) = x
        rw [← pointsMap_comp, hid, pointsMap_id]
    have hsep : Presieve.IsSeparatedFor L.obj S.arrows :=
      (Presheaf.IsSheaf.isSheafFor L.property S hS).isSeparatedFor
    let toLocalA := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj U) e)
    let toLocal0A := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj U) e0)
    let x₁ := toLocalA (z • toLocalA.symm s)
    let x₂ := toLocal0A (z • toLocal0A.symm s)
    change x₁ = x₂
    apply hsep.ext
    intro W hWarrow hg
    obtain ⟨q, h, rfl⟩ := Sieve.ofArrows.exists hg
    let fq := (fB q).op
    let zB := G.obj.map fq z
    let sB := L.obj.map fq s
    let toLocalB := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj (op (B q))) e)
    let toLocal0B := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
      Q.obj.obj (op (B q))) e0)
    have hsymm : P.sheaf.obj.map fq (toLocalA.symm s) = toLocalB.symm sB := by
      apply toLocalB.injective
      calc toLocalB (P.sheaf.obj.map fq (toLocalA.symm s))
          = L.obj.map fq (toLocalA (toLocalA.symm s)) :=
            cast_map e fq (toLocalA.symm s)
        _ = L.obj.map fq s := by rw [Equiv.apply_symm_apply]
        _ = toLocalB (toLocalB.symm sB) :=
            (Equiv.apply_symm_apply toLocalB sB).symm
    have hsymm0 : P0.sheaf.obj.map fq (toLocal0A.symm s) = toLocal0B.symm sB := by
      apply toLocal0B.injective
      calc toLocal0B (P0.sheaf.obj.map fq (toLocal0A.symm s))
          = L.obj.map fq (toLocal0A (toLocal0A.symm s)) :=
            cast_map e0 fq (toLocal0A.symm s)
        _ = L.obj.map fq s := by rw [Equiv.apply_symm_apply]
        _ = toLocal0B (toLocal0B.symm sB) :=
            (Equiv.apply_symm_apply toLocal0B sB).symm
    have hx1 : L.obj.map fq x₁ =
        toLocalB (zB • toLocalB.symm sB) := by
      calc L.obj.map fq (toLocalA (z • toLocalA.symm s))
          = toLocalB (P.sheaf.obj.map fq (z • toLocalA.symm s)) :=
            (cast_map e fq (z • toLocalA.symm s)).symm
        _ = toLocalB ((G.obj.map fq z) • (P.sheaf.obj.map fq (toLocalA.symm s))) := by
            rw [P.map_smul]
        _ = toLocalB (zB • toLocalB.symm sB) := by rw [hsymm]
    have hx2 : L.obj.map fq x₂ =
        toLocal0B (zB • toLocal0B.symm sB) := by
      calc L.obj.map fq (toLocal0A (z • toLocal0A.symm s))
          = toLocal0B (P0.sheaf.obj.map fq (z • toLocal0A.symm s)) :=
            (cast_map e0 fq (z • toLocal0A.symm s)).symm
        _ = toLocal0B ((G.obj.map fq z) • (P0.sheaf.obj.map fq (toLocal0A.symm s))) := by
            rw [P0.map_smul]
        _ = toLocal0B (zB • toLocal0B.symm sB) := by rw [hsymm0]
    have haff := affine_chart_law P e hact (B q) (hBaff q) (Vof q : Y.Opens)
      (Vof q).2 (hBimg q) zB sB
    have hx1' : L.obj.map fq x₁ = toLocalB (zB • toLocalB.symm sB) := hx1
    have hx2' : L.obj.map fq x₂ = toLocal0B (zB • toLocal0B.symm sB) := hx2
    -- rewrite restrictions along the factorization h
    have hres0 : L.obj.map fq x₁ = L.obj.map fq x₂ := by
      rw [hx1', hx2', haff]
    have hres : L.obj.map (h ≫ fB q).op x₁ = L.obj.map (h ≫ fB q).op x₂ := by
      have hop : (h ≫ fB q).op = fq ≫ h.op := by
        rw [op_comp]
      rw [hop, Functor.map_comp]
      simpa only [types_comp_apply] using congrArg (L.obj.map h.op) hres0
    exact hres
  let DV := F.ΓRes (op V) (toSections D)
  let a := abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd DV)
  let sV := (restrictLifts (asOver g)).val (op V)
  let sD := (restrictLifts (asOver (D +ᵥ g))).val (op V)
  let toLocal0 := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
    Q.obj.obj (op V)) e0)
  let toLocalP := Equiv.cast (congrArg (fun Q : Sheaf (Et X) (Type (u + 1)) =>
    Q.obj.obj (op V)) e)
  change sD = toLocalP (a • toLocalP.symm sV)
  have h1 : sD = toLocal0 (a • toLocal0.symm sV) := hlaw0 g D V
  have h2 : toLocalP (a • toLocalP.symm sV) =
      toLocal0 (a • toLocal0.symm sV) := hact_eq (op V) a sV
  exact h1.trans h2.symm

end HodgeAtoms.Stack
