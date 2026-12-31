module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Charts" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

variable {B T T' Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    (b' : T' ⟶ B)
    (q : Y ⟶ B)
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (flat : HoldsViaSome @Flat π'.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square in
/-- On a chosen lifted scheme chart, the comparison is a square-zero
thickening. Sections of the local-lift sheaf are represented by scheme
morphisms over the base restricting to the original chart map. -/
theorem localLift_chartCompatibility :
    let b := AlgSpace.ofScheme.map b'
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ b)
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ b = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (A : Charts X),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      IsPullback jA πA πA' i ∧ IsSquareZeroThickening jA ∧ jA.ker = i.ker.comap πA' ∧
        (∀ l, jA ≫ asScheme l = fA ∧ asScheme l ≫ q = πA' ≫ b') ∧
        (∀ (g : A'.U ⟶ Y), jA ≫ g = fA → g ≫ q = πA' ≫ b' → ∃ l, asScheme l = g) := by
  intro b p X₀ X₁ f₀ j₀ hj L invariance lift c A A' jA πA πA' fA asScheme
  let v := invariance.choose_spec.choose
  let v' := invariance.choose_spec.choose_spec.choose
  have hv := invariance.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hv' := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hc := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hchartF : AlgSpace.ofScheme.map fA = A.chart.inv ≫ v.app A ≫ f := by
    ext1
    rw [AlgSpace.ofScheme_map_hom]
    change yoneda.map (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)) =
      (A.chart.inv ≫ v.app A ≫ f).hom
    change yoneda.map (yoneda.preimage (homOfStrongTrans
      (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)))) =
      (A.chart.inv ≫ v.app A ≫ f).hom
    rw [yoneda.map_preimage]
    change homOfStrongTrans (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) =
      A.chart.inv.hom ≫ (v.app A).hom ≫ f.hom
    rw [hv A]
    change homOfStrongTrans (((HodgeAtoms.Stack.ofPresheafHom A.chart.inv.hom).vcomp
      A.object.v).vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) =
      A.chart.inv.hom ≫ homOfStrongTrans A.object.v ≫ f.hom
    ext s x
    rfl
  have hchartπ : AlgSpace.ofScheme.map πA = A.chart.inv ≫ v.app A ≫ π := by
    ext1
    rw [AlgSpace.ofScheme_map_hom]
    change yoneda.map (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)) =
      (A.chart.inv ≫ v.app A ≫ π).hom
    change yoneda.map (yoneda.preimage (homOfStrongTrans
      (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom π.hom)))) =
      (A.chart.inv ≫ v.app A ≫ π).hom
    rw [yoneda.map_preimage]
    change homOfStrongTrans (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom π.hom)) =
      A.chart.inv.hom ≫ (v.app A).hom ≫ π.hom
    rw [hv A]
    change homOfStrongTrans (((HodgeAtoms.Stack.ofPresheafHom A.chart.inv.hom).vcomp
      A.object.v).vcomp (HodgeAtoms.Stack.ofPresheafHom π.hom)) =
      A.chart.inv.hom ≫ homOfStrongTrans A.object.v ≫ π.hom
    ext s x
    rfl
  have hchartπ' : AlgSpace.ofScheme.map πA' = A'.chart.inv ≫ v'.app A' ≫ π' := by
    ext1
    rw [AlgSpace.ofScheme_map_hom]
    change yoneda.map (schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)) =
      (A'.chart.inv ≫ v'.app A' ≫ π').hom
    change yoneda.map (yoneda.preimage (homOfStrongTrans
      (A'.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom π'.hom)))) =
      (A'.chart.inv ≫ v'.app A' ≫ π').hom
    rw [yoneda.map_preimage]
    change homOfStrongTrans (A'.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom π'.hom)) =
      A'.chart.inv.hom ≫ (v'.app A').hom ≫ π'.hom
    rw [hv' A']
    change homOfStrongTrans (((HodgeAtoms.Stack.ofPresheafHom A'.chart.inv.hom).vcomp
      A'.object.v).vcomp (HodgeAtoms.Stack.ofPresheafHom π'.hom)) =
      A'.chart.inv.hom ≫ homOfStrongTrans A'.object.v ≫ π'.hom
    ext s x
    rfl
  have htri : ∀ l : L.obj.obj (op A), c.app A ≫ l.val.left = v.app A ≫ f := by
    intro l
    have hleft := congrArg Over.Hom.left l.property
    exact hleft
  have hover : ∀ l : L.obj.obj (op A),
      l.val.left ≫ AlgSpace.ofScheme.map q =
        v'.app A' ≫ π' ≫ AlgSpace.ofScheme.map b' := by
    intro l
    exact l.val.w
  have hof : ∀ l, jA ≫ asScheme l = fA ∧ asScheme l ≫ q = πA' ≫ b' := by
    intro l
    refine ⟨?_, ?_⟩
    · apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_comp, hchartF]
      change AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
          (A.chart.inv ≫ c.app A ≫ A'.chart.hom)) ≫
        AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)) =
        A.chart.inv ≫ v.app A ≫ f
      rw [AlgSpace.ofScheme.map_preimage, AlgSpace.ofScheme.map_preimage]
      calc (A.chart.inv ≫ c.app A ≫ A'.chart.hom) ≫ (A'.chart.inv ≫ l.val.left)
          = A.chart.inv ≫ c.app A ≫ A'.chart.hom ≫ A'.chart.inv ≫ l.val.left := by
            simp only [Category.assoc]
        _ = A.chart.inv ≫ (c.app A ≫ l.val.left) := by
            rw [← Category.assoc A'.chart.hom A'.chart.inv l.val.left,
              A'.chart.hom_inv_id]
            exact congrArg (fun t => A.chart.inv ≫ c.app A ≫ t)
              (Category.id_comp l.val.left)
        _ = A.chart.inv ≫ (v.app A ≫ f) :=
            congrArg (A.chart.inv ≫ ·) (htri l)
        _ = A.chart.inv ≫ v.app A ≫ f := by
            simp only [Category.assoc]
    · apply AlgSpace.ofScheme.map_injective
      rw [Functor.map_comp, Functor.map_comp, hchartπ']
      change AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
          (A'.chart.inv ≫ l.val.left)) ≫ AlgSpace.ofScheme.map q =
        (A'.chart.inv ≫ v'.app A' ≫ π') ≫ AlgSpace.ofScheme.map b'
      rw [AlgSpace.ofScheme.map_preimage]
      calc (A'.chart.inv ≫ l.val.left) ≫ AlgSpace.ofScheme.map q
          = A'.chart.inv ≫ (l.val.left ≫ AlgSpace.ofScheme.map q) :=
            Category.assoc _ _ _
        _ = A'.chart.inv ≫ (v'.app A' ≫ π' ≫ AlgSpace.ofScheme.map b') :=
            congrArg (A'.chart.inv ≫ ·) (hover l)
        _ = (A'.chart.inv ≫ v'.app A' ≫ π') ≫ AlgSpace.ofScheme.map b' := by
            simp only [Category.assoc]
  have hto : ∀ (g : A'.U ⟶ Y), jA ≫ g = fA → g ≫ q = πA' ≫ b' →
      ∃ l, asScheme l = g := by
    intro g hg1 hg2
    refine ⟨⟨Over.homMk (A'.chart.hom ≫ AlgSpace.ofScheme.map g) ?_, ?_⟩, ?_⟩
    · change (A'.chart.hom ≫ AlgSpace.ofScheme.map g) ≫ AlgSpace.ofScheme.map q =
        v'.app A' ≫ π' ≫ AlgSpace.ofScheme.map b'
      calc (A'.chart.hom ≫ AlgSpace.ofScheme.map g) ≫ AlgSpace.ofScheme.map q
          = A'.chart.hom ≫ (AlgSpace.ofScheme.map g ≫ AlgSpace.ofScheme.map q) :=
            Category.assoc _ _ _
        _ = A'.chart.hom ≫ AlgSpace.ofScheme.map (g ≫ q) := by
            rw [Functor.map_comp]
        _ = A'.chart.hom ≫ AlgSpace.ofScheme.map (πA' ≫ b') :=
            congrArg (fun t => A'.chart.hom ≫ AlgSpace.ofScheme.map t) hg2
        _ = A'.chart.hom ≫ ((A'.chart.inv ≫ v'.app A' ≫ π') ≫
              AlgSpace.ofScheme.map b') := by
            rw [Functor.map_comp, hchartπ']
        _ = A'.chart.hom ≫ A'.chart.inv ≫ v'.app A' ≫ π' ≫
              AlgSpace.ofScheme.map b' := by
            simp only [Category.assoc]
        _ = v'.app A' ≫ π' ≫ AlgSpace.ofScheme.map b' := by
            rw [← Category.assoc A'.chart.hom A'.chart.inv
              (v'.app A' ≫ π' ≫ AlgSpace.ofScheme.map b'), A'.chart.hom_inv_id]
            exact congrArg (fun t => t ≫ π' ≫ AlgSpace.ofScheme.map b')
              (Category.id_comp (v'.app A'))
    · apply Over.OverMorphism.ext
      change c.app A ≫ (A'.chart.hom ≫ AlgSpace.ofScheme.map g) = v.app A ≫ f
      have hg1' : A.chart.inv ≫ (c.app A ≫ (A'.chart.hom ≫ AlgSpace.ofScheme.map g)) =
          A.chart.inv ≫ (v.app A ≫ f) := by
        have hm := congrArg AlgSpace.ofScheme.map hg1
        rw [Functor.map_comp, hchartF] at hm
        change AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
            (A.chart.inv ≫ c.app A ≫ A'.chart.hom)) ≫ AlgSpace.ofScheme.map g =
          A.chart.inv ≫ v.app A ≫ f at hm
        rw [AlgSpace.ofScheme.map_preimage] at hm
        calc A.chart.inv ≫ (c.app A ≫ (A'.chart.hom ≫ AlgSpace.ofScheme.map g))
            = (A.chart.inv ≫ c.app A ≫ A'.chart.hom) ≫ AlgSpace.ofScheme.map g := by
              simp only [Category.assoc]
          _ = A.chart.inv ≫ v.app A ≫ f := hm
          _ = A.chart.inv ≫ (v.app A ≫ f) := by
              simp only [Category.assoc]
      calc c.app A ≫ (A'.chart.hom ≫ AlgSpace.ofScheme.map g)
          = A.chart.hom ≫ (A.chart.inv ≫
              (c.app A ≫ (A'.chart.hom ≫ AlgSpace.ofScheme.map g))) := by
            rw [← Category.assoc A.chart.hom A.chart.inv _, A.chart.hom_inv_id]
            exact (Category.id_comp (c.app A ≫
              (A'.chart.hom ≫ AlgSpace.ofScheme.map g))).symm
        _ = A.chart.hom ≫ (A.chart.inv ≫ (v.app A ≫ f)) :=
            congrArg _ hg1'
        _ = v.app A ≫ f := by
            rw [← Category.assoc A.chart.hom A.chart.inv _, A.chart.hom_inv_id]
            exact (Category.id_comp (v.app A ≫ f)).symm
    · change AlgSpace.ofScheme.preimage (A'.chart.inv ≫
          (A'.chart.hom ≫ AlgSpace.ofScheme.map g)) = g
      calc AlgSpace.ofScheme.preimage (A'.chart.inv ≫
            (A'.chart.hom ≫ AlgSpace.ofScheme.map g))
          = AlgSpace.ofScheme.preimage ((A'.chart.inv ≫ A'.chart.hom) ≫
              AlgSpace.ofScheme.map g) :=
            congrArg _ (Category.assoc _ _ _).symm
        _ = AlgSpace.ofScheme.preimage (𝟙 _ ≫ AlgSpace.ofScheme.map g) :=
            congrArg _ (congrArg (· ≫ AlgSpace.ofScheme.map g) A'.chart.inv_hom_id)
        _ = AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map g) :=
            congrArg _ (Category.id_comp _)
        _ = g := AlgSpace.ofScheme.preimage_map g
  have hpaste : IsPullback (c.app A) (v.app A ≫ π) (v'.app A' ≫ π')
      (AlgSpace.ofScheme.map i) :=
    (hc A).paste_vert square
  have hpullAlg : IsPullback (AlgSpace.ofScheme.map jA) (AlgSpace.ofScheme.map πA)
      (AlgSpace.ofScheme.map πA') (AlgSpace.ofScheme.map i) := by
    refine hpaste.of_iso' A.chart.symm A'.chart.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change A.chart.inv ≫ c.app A =
        AlgSpace.ofScheme.map (AlgSpace.ofScheme.preimage
          (A.chart.inv ≫ c.app A ≫ A'.chart.hom)) ≫ A'.chart.inv
      rw [AlgSpace.ofScheme.map_preimage]
      symm
      calc (A.chart.inv ≫ c.app A ≫ A'.chart.hom) ≫ A'.chart.inv
          = A.chart.inv ≫ c.app A ≫ A'.chart.hom ≫ A'.chart.inv := by
            simp only [Category.assoc]
        _ = A.chart.inv ≫ c.app A := by
            rw [A'.chart.hom_inv_id]
            exact congrArg (A.chart.inv ≫ ·) (Category.comp_id _)
    · exact hchartπ.symm.trans (Category.comp_id _).symm
    · exact hchartπ'.symm.trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have hpull : IsPullback jA πA πA' i :=
    IsPullback.of_map_of_faithful AlgSpace.ofScheme hpullAlg
  have hker : jA.ker = i.ker.comap πA' := by
    haveI : IsClosedImmersion i := hi.1
    exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback i hpull
  have hsqz : IsSquareZeroThickening jA := by
    have hci : IsClosedImmersion jA :=
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback hpull.flip hi.1
    refine ⟨hci, ?_⟩
    rw [hker, ← Scheme.IdealSheafData.comap_pow, hi.2]
    simp
  exact ⟨hpull, hsqz, hker, hof, hto⟩

open Scheme.Modules in
/-- The chart transport over an identity leaves a module map unchanged. -/
private theorem chartHom_identity {V : Scheme.{u}} (a : V ⟶ Y) (p : V ⟶ T)
    (M : Y.Modules) (N : T.Modules) (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N)
    (v : V ⟶ V) (hv : v = 𝟙 V) (ha : v ≫ a = a) (hp : v ≫ p = p) :
    (pullbackCongr ha).inv.app M ≫ (pullbackComp v a).inv.app M ≫
      (Scheme.Modules.pullback v).map φ ≫ (pullbackComp v p).hom.app N ≫
      (pullbackCongr hp).hom.app N = φ := by
  subst v
  have h {Z : Scheme.{u}} (z : V ⟶ Z) (P : Z.Modules) :
      (pullbackComp (𝟙 V) z).hom.app P ≫
        (pullbackCongr (Category.id_comp z)).hom.app P =
      (pullbackId V).hom.app ((Scheme.Modules.pullback z).obj P) := by
    apply (cancel_epi ((pullbackComp (𝟙 V) z).inv.app P)).1
    rw [Iso.inv_hom_id_app_assoc, pseudofunctor_right_unitality_app]
    simp only [pullbackCongr, eqToIso.hom, eqToHom_app]
  rw [h p N]
  have hn : (Scheme.Modules.pullback (𝟙 V)).map φ ≫ (pullbackId V).hom.app _ =
      (pullbackId V).hom.app _ ≫ φ := (pullbackId V).hom.naturality φ
  rw [hn, ← h a M, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_assoc]

/-- On a scheme chart, evaluation against a coefficient section defines a
morphism out of the pulled-back differential sheaf. -/
theorem chartCoefficient_differentialHom_exists
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    ∀ D : M.val.obj (op A),
      ∃ θ : (Scheme.Modules.pullback fA).obj Ω ⟶ (Scheme.Modules.pullback πA).obj J,
        θ = coefficientChartEquiv q (i ≫ b') J hJ X
          (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D ∧
        ∀ (U : Y.Opens) (hU : ⊤ ≤ fA ⁻¹ᵁ U) (a : Γ(Y, U)),
          let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
            (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
              ((HodgeAtoms.schemeDifferentialPair q).2.d a))
          θ.app ⊤ dx = derivationValue q (i ≫ b') X π f hf J hJ A D U hU a := by
  intro S OS M fA πA Ω D
  let θ := coefficientChartEquiv q (i ≫ b') J hJ X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D
  obtain ⟨hΩ, hJ', heval⟩ := coefficientChartEquiv_eval q (i ≫ b') J hJ X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A D (𝟙 A)
  have hv : AlgSpace.ofScheme.preimage
      (A.chart.inv ≫ (𝟙 A.object.V) ≫ A.chart.hom) = 𝟙 A.U := by
    rw [Category.id_comp, A.chart.inv_hom_id, Functor.preimage_id]
  have hidθ := chartHom_identity fA πA Ω J θ _ hv hΩ hJ'
  let Nq : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
  let Kq : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
    quasiCoherentPullback X T π J hJ
  have hθ : ∀ x : Nq.val.obj (op A),
      ((SheafOfModules.ihomObjEquiv (R := OS) Nq Kq A D).val.app
        (op (Over.mk (𝟙 A))) x).down = θ.app ⊤ x.down := by
    intro x
    exact (heval x).trans (congrArg (fun m : (Scheme.Modules.pullback fA).obj Ω ⟶
      (Scheme.Modules.pullback πA).obj J => m.app ⊤ x.down) hidθ)
  refine ⟨θ, rfl, ?_⟩
  intro U hU a
  let dx := ((Scheme.Modules.pullback fA).obj Ω).val.map (homOfLE hU).op
    (((Scheme.Modules.pullbackPushforwardAdjunction fA).unit.app Ω).app U
      ((HodgeAtoms.schemeDifferentialPair q).2.d a))
  show θ.app ⊤ dx = derivationValue q (i ≫ b') X π f hf J hJ A D U hU a
  have h1 := hθ (ULift.up dx)
  have h2 := derivationValue_eq_ihomObjEquiv q (i ≫ b') X π f hf J hJ A D U hU a
  exact h1.symm.trans h2.symm

include flat in
/-- Flatness on one atlas gives flatness on every scheme chart, by
descent from its pullback along that atlas. -/
theorem chartProjection_flat (A : Charts X') :
    Flat (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π'.hom)) := by
  obtain ⟨P, hP⟩ := (holdsViaSome_iff_exists π'.hom).mp flat
  let a : yoneda.obj A.U ⟶ X'.obj := homOfStrongTrans A.toX
  let r := P.isEtaleAtlas.relativelyRepresentable
  let W := r.pullback a
  let u : W ⟶ P.U := r.fst' a
  let v : W ⟶ A.U := r.snd a
  have hpb : IsPullback (yoneda.map u) (yoneda.map v) P.a a := r.isPullback' a
  have hv : Etale v := P.isEtaleAtlas.etale_snd a
  have hsv : Surjective v := P.isEtaleAtlas.surjective_snd a
  have hA : IsRepresentableWith (HoldsViaSome @Etale) A.toX :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).mp (iso_isEtaleSpaceHom A.chart.symm)) A.object.isEtale
  obtain ⟨R, hR⟩ := hA.2.2 P.U (HodgeAtoms.Stack.ofPresheafHom P.a)
  obtain ⟨l, hl⟩ := SpaceRep.exists_isPullback (X := AlgSpace.ofScheme.obj A.U) (Y := X')
    (m := A.toX) R
  have hpa : homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom P.a) = P.a := by
    ext S x
    rfl
  rw [hpa] at hl
  let e : R.space ≅ yoneda.obj W := hl.isoIsPullback _ _ hpb.flip
  have he : e.hom ≫ yoneda.map u = R.toBase := hl.isoIsPullback_hom_snd _ _ hpb.flip
  have hu : Etale u := by
    apply (holdsViaSome_etale_iff_scheme_etale_component u).mp
    obtain ⟨Q, hQ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    apply (holdsViaSome_iff_exists _).mpr
    refine ⟨⟨Q.U, Q.a ≫ e.hom, Q.isEtaleAtlas.comp_iso e⟩, ?_⟩
    change Etale (yoneda.preimage ((Q.a ≫ e.hom) ≫ yoneda.map u))
    rw [Category.assoc, he]
    exact hQ
  let p := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  let t := yoneda.preimage (P.a ≫ π'.hom)
  have hp : yoneda.map p = a ≫ π'.hom := by
    change yoneda.map (yoneda.preimage (homOfStrongTrans
      (A.toX.vcomp (HodgeAtoms.Stack.ofPresheafHom π'.hom)))) = _
    rw [Functor.map_preimage]
    ext S x
    rfl
  have hw : v ≫ p = u ≫ t := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hp, show yoneda.map t = P.a ≫ π'.hom
      from yoneda.map_preimage _]
    exact (Category.assoc (yoneda.map v) a π'.hom).symm.trans
      ((congrArg (· ≫ π'.hom) hpb.w.symm).trans (Category.assoc _ _ _))
  have ht : Flat t := hP
  have hflat : Flat (v ≫ p) := hw.symm ▸ (inferInstance : Flat (u ≫ t))
  exact Flat.of_comp_surjective v p

open Scheme.Modules in
/-- Transport of a morphism between two pullbacks is compatible with
composition of chart maps. -/
private theorem chartHom_comp {A V W : Scheme.{u}} (a : A ⟶ Y) (p : A ⟶ T)
    (M : Y.Modules) (N : T.Modules)
    (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N)
    (v : V ⟶ A) (w : W ⟶ V) (u : W ⟶ A) (hu : w ≫ v = u)
    {b : V ⟶ Y} {r : V ⟶ T} {d : W ⟶ Y} {s : W ⟶ T}
    (ha : v ≫ a = b) (hp : v ≫ p = r) (hb : w ≫ b = d) (hr : w ≫ r = s)
    (hd : u ≫ a = d) (hs : u ≫ p = s)
    (ψ : (Scheme.Modules.pullback b).obj M ⟶ (Scheme.Modules.pullback r).obj N)
    (hψ : ψ = (pullbackCongr ha).inv.app M ≫ (pullbackComp v a).inv.app M ≫
      (Scheme.Modules.pullback v).map φ ≫ (pullbackComp v p).hom.app N ≫
      (pullbackCongr hp).hom.app N) :
    (pullbackCongr hb).inv.app M ≫ (pullbackComp w b).inv.app M ≫
      (Scheme.Modules.pullback w).map ψ ≫ (pullbackComp w r).hom.app N ≫
      (pullbackCongr hr).hom.app N =
    (pullbackCongr hd).inv.app M ≫ (pullbackComp u a).inv.app M ≫
      (Scheme.Modules.pullback u).map φ ≫ (pullbackComp u p).hom.app N ≫
      (pullbackCongr hs).hom.app N := by
  subst ψ u b r d s
  have hn : (Scheme.Modules.pullback w).map ((Scheme.Modules.pullback v).map φ) ≫
        (pullbackComp w v).hom.app _ =
      (pullbackComp w v).hom.app _ ≫ (Scheme.Modules.pullback (w ≫ v)).map φ :=
    (pullbackComp w v).hom.naturality φ
  simp only [pullbackCongr, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_refl,
    NatTrans.id_app, Category.id_comp, Category.comp_id,
    Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback w).map ((Scheme.Modules.pullback v).map φ))
    ((pullbackComp w v).hom.app _), hn]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The chart identification of the coefficient sheaf commutes with restriction. -/
theorem chartCoefficient_restrict
    (J : T.Modules) (hJ : J.IsQuasicoherent) {A V : Charts X} (r : V ⟶ A) :
    let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    let F := coefficientSheaf q (i ≫ b') J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let a := fun U : Charts X => schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom f.hom)
    let p := fun U : Charts X => schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom)
    let E := fun U : Charts X => coefficientChartEquiv q (i ≫ b') J hJ X
      (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf U
    let v := AlgSpace.ofScheme.preimage (V.chart.inv ≫ r.hom.φ ≫ A.chart.hom)
    ∀ (ha : v ≫ a A = a V) (hp : v ≫ p A = p V) (D : F.val.obj (op A)),
      E V (F.val.map r.op D) =
        (Scheme.Modules.pullbackCongr ha).inv.app Ω ≫
        (Scheme.Modules.pullbackComp v (a A)).inv.app Ω ≫
        (Scheme.Modules.pullback v).map (E A D) ≫
        (Scheme.Modules.pullbackComp v (p A)).hom.app J ≫
        (Scheme.Modules.pullbackCongr hp).hom.app J := by
  intro Ω F a p E v ha hp D
  let O' : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
      (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let M := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
  let N := quasiCoherentPullback X T π J hJ
  let ψ := (Scheme.Modules.pullbackCongr ha).inv.app Ω ≫
    (Scheme.Modules.pullbackComp v (a A)).inv.app Ω ≫
    (Scheme.Modules.pullback v).map (E A D) ≫
    (Scheme.Modules.pullbackComp v (p A)).hom.app J ≫
    (Scheme.Modules.pullbackCongr hp).hom.app J
  obtain ⟨t, ht⟩ := (E V).surjective ψ
  refine (congrArg (E V) (show F.val.map r.op D = t from ?_)).trans ht
  apply (SheafOfModules.ihomObjEquiv (R := O') M N V).injective
  ext W x
  obtain ⟨⟨W, _, arrow⟩⟩ := W
  let z : W ⟶ V := arrow
  have hv := coefficientChartEquiv_eval q (i ≫ b') J hJ X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf V
  have hu := coefficientChartEquiv_eval q (i ≫ b') J hJ X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
  obtain ⟨hb, hr, heval⟩ := hv t (V := W) z
  obtain ⟨hd, hs, heval'⟩ := hu D (V := W) (z ≫ r)
  let w := AlgSpace.ofScheme.preimage (W.chart.inv ≫ z.hom.φ ≫ V.chart.hom)
  let u := AlgSpace.ofScheme.preimage (W.chart.inv ≫ (z ≫ r : W ⟶ A).hom.φ ≫ A.chart.hom)
  have hw : w ≫ v = u := by
    apply AlgSpace.ofScheme.map_injective
    dsimp only [w, v, u]
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rfl
  have hmap := SheafOfModules.ihomObjEquiv_map_app (R := O') M N D r (W := W) z x
  refine ULift.ext ((congrArg ULift.down hmap).trans ((heval' x).trans ?_))
  refine Eq.trans ?_ (heval x).symm
  apply congrArg (fun m : (Scheme.Modules.pullback (a W)).obj Ω ⟶
    (Scheme.Modules.pullback (p W)).obj J => m.app ⊤ x.down)
  symm
  refine chartHom_comp _ _ _ _ _ v _ _ hw ha hp hb hr hd hs _ ?_
  exact ht

open Scheme.Modules in
/-- Conjugating a morphism between pulled-back modules by the identity pullback
transport is the identity. -/
theorem pullback_id_conj_eq {V : Scheme.{u}} (a : V ⟶ Y) (p : V ⟶ T)
    (M : Y.Modules) (N : T.Modules)
    (φ : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback p).obj N) :
    (pullbackCongr (Category.id_comp a)).inv.app M ≫ (pullbackComp (𝟙 V) a).inv.app M ≫
      (Scheme.Modules.pullback (𝟙 V)).map φ ≫ (pullbackComp (𝟙 V) p).hom.app N ≫
      (pullbackCongr (Category.id_comp p)).hom.app N = φ :=
  chartHom_identity a p M N φ (𝟙 V) rfl (Category.id_comp a) (Category.id_comp p)

/-- Any two admissible étale-lifting witnesses for a nilpotent closed immersion of
algebraic spaces have canonically isomorphic lifted charts on every chart `A`,
intertwining the structure maps and Cartesian comparisons. -/
theorem localLift_chartIso_exists
    (hj : MorphismProperty.presheaf
      (fun _ _ a => IsClosedImmersion a ∧ IsNilpotent (Scheme.Hom.ker a)) j.hom) :
    let underlying (Z : AlgSpace.{u}) : (Charts Z) ⥤ AlgSpace.{u} :=
      { obj := fun A => A.object.V
        map := fun r => r.hom.φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let v' := invariance.choose_spec.choose_spec.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (e : (Charts X) ≌ (Charts X'))
      (v₁ : underlying X ⟶ (Functor.const _).obj X)
      (v'₁ : underlying X' ⟶ (Functor.const _).obj X')
      (c₁ : underlying X ⟶ e.functor ⋙ underlying X'),
      (∀ W, (v₁.app W).hom = homOfStrongTrans W.object.v) →
      (∀ W, (v'₁.app W).hom = homOfStrongTrans W.object.v) →
      (∀ W, IsPullback (c₁.app W) (v₁.app W) (v'₁.app (e.functor.obj W)) j) →
      ∀ (A : Charts X),
        let A₀' := lift.functor.obj A
        let A' := e.functor.obj A
        ∃ φ : A'.object.V ≅ A₀'.object.V,
          φ.hom ≫ v'.app A₀' = v'₁.app A' ∧ c₁.app A ≫ φ.hom = c.app A := by
  intro underlying invariance lift v' c e v₁ v'₁ c₁ hv₁ hv'₁ hc₁ A A₀' A'
  let v := invariance.choose_spec.choose
  have hv := invariance.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hv' := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hc := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hv_eq : ∀ W, v₁.app W = v.app W := fun W => by
    ext1; exact (hv₁ W).trans (hv W).symm
  have hv'_eq : ∀ W, v'₁.app W = v'.app W := fun W => by
    ext1; exact (hv'₁ W).trans (hv' W).symm
  have hpbA : IsPullback (c₁.app A) (v.app A) (v'.app A') j := by
    rw [← hv_eq A, ← hv'_eq A']
    exact hc₁ A
  let B : Charts X := lift.inverse.obj A'
  let ε : lift.functor.obj B ≅ A' := lift.counitIso.app A'
  let ε_V : (lift.functor.obj B).object.V ≅ A'.object.V := (underlying X').mapIso ε
  have hεv : ε_V.hom ≫ v'.app A' = v'.app (lift.functor.obj B) :=
    (v'.naturality ε.hom).trans (Category.comp_id _)
  have hpbB : IsPullback (c.app B ≫ ε_V.hom) (v.app B) (v'.app A') j := by
    refine (hc B).of_iso' (Iso.refl _) ε_V.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      change ε_V.inv ≫ v'.app (lift.functor.obj B) = v'.app A'
      rw [← hεv, Iso.inv_hom_id_assoc]
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  let ψ_V : B.object.V ≅ A.object.V := hpbB.isoIsPullback _ _ hpbA
  have hψ_fst : ψ_V.hom ≫ c₁.app A = c.app B ≫ ε_V.hom :=
    hpbB.isoIsPullback_hom_fst _ _ hpbA
  have hψ_snd : ψ_V.hom ≫ v.app A = v.app B :=
    hpbB.isoIsPullback_hom_snd _ _ hpbA
  have hψ_inv_snd : ψ_V.inv ≫ v.app B = v.app A := by
    rw [← hψ_snd, Iso.inv_hom_id_assoc]
  let mkHom {U₁ U₂ : Charts X} (m : U₁.object.V ⟶ U₂.object.V)
      (hm : m ≫ v.app U₂ = v.app U₁) : U₁ ⟶ U₂ :=
    have hm' : m.hom ≫ homOfStrongTrans U₂.object.v = homOfStrongTrans U₁.object.v := by
      rw [← hv U₁, ← hv U₂]
      exact congrArg (fun k => k.hom) hm
    InducedCategory.homMk (EtaleSiteHom.ofComponents m
      (fun T x => Pseudofunctor.ofPresheaf.isoMk
        (congrArg (fun k : U₁.object.V.obj ⟶ X.obj => k.app T x) hm').symm)
      (fun _ _ => Subsingleton.elim _ _))
  have heq_discrete : ∀ {C : Type (u + 1)} [Category.{u} C]
      [∀ a b : C, Subsingleton (a ⟶ b)] {a b₁ b₂ : C} (hb : b₁ = b₂)
      (m₁ : a ⟶ b₁) (m₂ : a ⟶ b₂), m₁ ≍ m₂ := by
    intro C _ _ a b₁ b₂ hb m₁ m₂
    subst hb
    exact heq_of_eq (Subsingleton.elim m₁ m₂)
  have extChart {U₁ U₂ : Charts X} {r₁ r₂ : U₁ ⟶ U₂}
      (hφ : r₁.hom.φ = r₂.hom.φ) : r₁ = r₂ := by
    apply InducedCategory.hom_ext
    refine EtaleSiteHom.ext_α hφ (fun T x =>
      heq_discrete
        (b₁ := (U₂.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (r₁.hom.φ.hom.app T x))))
        (b₂ := (U₂.object.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (r₂.hom.φ.hom.app T x))))
        (by rw [hφ]) (r₁.hom.α T x).hom (r₂.hom.α T x).hom)
  let ψ : B ≅ A :=
    { hom := mkHom ψ_V.hom hψ_snd
      inv := mkHom ψ_V.inv hψ_inv_snd
      hom_inv_id := extChart ψ_V.hom_inv_id
      inv_hom_id := extChart ψ_V.inv_hom_id }
  let φ_chart : A' ≅ A₀' := ε.symm ≪≫ lift.functor.mapIso ψ
  let φ : A'.object.V ≅ A₀'.object.V := (underlying X').mapIso φ_chart
  refine ⟨φ, ?_, ?_⟩
  · exact ((v'.naturality φ_chart.hom).trans (Category.comp_id _)).trans (hv'_eq A').symm
  · apply (cancel_epi ψ_V.hom).mp
    have hnat : ψ_V.hom ≫ c.app A = c.app B ≫ ((underlying X').map (lift.functor.map ψ.hom)) :=
      c.naturality ψ.hom
    calc ψ_V.hom ≫ c₁.app A ≫ φ.hom
        = (ψ_V.hom ≫ c₁.app A) ≫ ε_V.inv ≫ (underlying X').map (lift.functor.map ψ.hom) := by
          simp only [φ, φ_chart, Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp,
            Category.assoc]
          rfl
      _ = (c.app B ≫ ε_V.hom) ≫ ε_V.inv ≫ (underlying X').map (lift.functor.map ψ.hom) := by
          rw [hψ_fst]
      _ = c.app B ≫ (underlying X').map (lift.functor.map ψ.hom) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ψ_V.hom ≫ c.app A := hnat.symm

include hi square in
/-- Chart lift compatibility transported along a compatible isomorphism `φ : A'.V ≅ A₀'.V`
to any other lifted chart `A'` with comparison `cA`. -/
theorem localLift_chartCompatibility_of_iso :
    let b := AlgSpace.ofScheme.map b'
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) :=
      Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ b)
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ b = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' square
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let v' := invariance.choose_spec.choose_spec.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (A : Charts X) (A' : Charts X') (cA : A.object.V ⟶ A'.object.V)
      (φ : A'.object.V ≅ (lift.functor.obj A).object.V),
      φ.hom ≫ v'.app (lift.functor.obj A) = v'.app A' →
      cA ≫ φ.hom = c.app A →
      let A₀' := lift.functor.obj A
      let jA₀ := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A₀'.chart.hom)
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ cA ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA₀' := schemeChartToBase A₀' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme₀ (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A₀'.chart.inv ≫ l.val.left)
      let asScheme (l : L.obj.obj (op A)) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ φ.hom ≫ l.val.left)
      Function.Injective asScheme ∧
      (IsPullback jA πA πA' i ∧ IsSquareZeroThickening jA ∧ jA.ker = i.ker.comap πA' ∧
        (∀ l, jA ≫ asScheme l = fA ∧ asScheme l ≫ q = πA' ≫ b') ∧
        (∀ (g : A'.U ⟶ Y), jA ≫ g = fA → g ≫ q = πA' ≫ b' → ∃ l, asScheme l = g)) ∧
      ∃ w : A'.U ≅ A₀'.U,
        jA ≫ w.hom = jA₀ ∧ w.hom ≫ πA₀' = πA' ∧ ∀ l, w.hom ≫ asScheme₀ l = asScheme l := by
  intro b p X₀ X₁ f₀ j₀ hj L invariance lift v' c A A' cA φ hφv hφc
    A₀' jA₀ jA πA πA₀' πA' fA asScheme₀ asScheme
  have hv' := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hcompat₀ := localLift_chartCompatibility i hi b' q j π π' square f hf A
  have hinj : Function.Injective asScheme := by
    intro s₁ s₂ h
    have he := congrArg AlgSpace.ofScheme.map h
    dsimp only [asScheme] at he
    rw [Functor.map_preimage, Functor.map_preimage] at he
    exact Subtype.ext (Over.OverMorphism.ext
      ((cancel_epi φ.hom).mp ((cancel_epi A'.chart.inv).mp he)))
  have hφ_hom : φ.hom.hom ≫ homOfStrongTrans A₀'.object.v = homOfStrongTrans A'.object.v := by
    rw [← hv' A₀', ← hv' A']
    exact congrArg (fun m => m.hom) hφv
  let r : A' ⟶ A₀' := InducedCategory.homMk (EtaleSiteHom.ofComponents φ.hom
    (fun T x => Pseudofunctor.ofPresheaf.isoMk
      (congrArg (fun m : A'.object.V.obj ⟶ X'.obj => m.app T x) hφ_hom).symm)
    (fun _ _ => Subsingleton.elim _ _))
  let wHom : A'.U ⟶ A₀'.U := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ φ.hom ≫ A₀'.chart.hom)
  let wInv : A₀'.U ⟶ A'.U := AlgSpace.ofScheme.preimage (A₀'.chart.inv ≫ φ.inv ≫ A'.chart.hom)
  let w : A'.U ≅ A₀'.U :=
    { hom := wHom
      inv := wInv
      hom_inv_id := by
        apply AlgSpace.ofScheme.map_injective
        dsimp only [wHom, wInv]
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          Functor.map_preimage, Functor.map_preimage]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
      inv_hom_id := by
        apply AlgSpace.ofScheme.map_injective
        dsimp only [wHom, wInv]
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
          Functor.map_preimage, Functor.map_preimage]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] }
  have hwj : jA ≫ w.hom = jA₀ := by
    apply AlgSpace.ofScheme.map_injective
    dsimp only [jA₀, jA, w, wHom]
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc cA φ.hom, hφc]
  have hwπ : w.hom ≫ πA₀' = πA' :=
    chartRealizationRestrictionBaseCompatibility (ofAlgSpace X').toSchPseudofunctor T'
      (op A₀') (op A') r.op (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  have hwl (l : L.obj.obj (op A)) : w.hom ≫ asScheme₀ l = asScheme l := by
    apply AlgSpace.ofScheme.map_injective
    dsimp only [w, wHom, asScheme₀, asScheme]
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage]
    simp only [Category.assoc]
    exact congrArg (fun y => A'.chart.inv ≫ φ.hom ≫ y) (A₀'.chart.hom_inv_id_assoc l.val.left)
  have hpb : IsPullback jA πA πA' i := by
    refine hcompat₀.1.of_iso' (Iso.refl _) w (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, Category.id_comp, hwj]
      rfl
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
      rfl
    · simp only [Iso.refl_hom, Category.comp_id]
      exact hwπ
    · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  have hker : jA.ker = i.ker.comap πA' := by
    have : IsClosedImmersion i := hi.1
    exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback i hpb
  have hsqz : IsSquareZeroThickening jA := by
    have hci : IsClosedImmersion jA :=
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback hpb.flip hi.1
    refine ⟨hci, ?_⟩
    rw [hker, ← Scheme.IdealSheafData.comap_pow, hi.2]
    simp
  refine ⟨hinj, ⟨hpb, hsqz, hker, fun l => ⟨?_, ?_⟩, fun g hg1 hg2 => ?_⟩, ⟨w, hwj, hwπ, hwl⟩⟩
  · rw [← hwl l, ← Category.assoc, hwj]
    exact (hcompat₀.2.2.2.1 l).1
  · rw [← hwl l, Category.assoc, (hcompat₀.2.2.2.1 l).2, ← Category.assoc, hwπ]
  · have hg1' : jA₀ ≫ w.inv ≫ g = fA := by
      rw [← hwj, Category.assoc, Iso.hom_inv_id_assoc]
      exact hg1
    have hg2' : (w.inv ≫ g) ≫ q = πA₀' ≫ b' := by
      rw [Category.assoc, hg2, ← hwπ, Category.assoc, Iso.inv_hom_id_assoc]
    obtain ⟨l, hl⟩ := hcompat₀.2.2.2.2 (w.inv ≫ g) hg1' hg2'
    have hl' : asScheme₀ l = w.inv ≫ g := hl
    exact ⟨l, (hwl l).symm.trans (by rw [hl', ← Category.assoc, w.hom_inv_id, Category.id_comp])⟩

end HodgeAtoms.Stack
