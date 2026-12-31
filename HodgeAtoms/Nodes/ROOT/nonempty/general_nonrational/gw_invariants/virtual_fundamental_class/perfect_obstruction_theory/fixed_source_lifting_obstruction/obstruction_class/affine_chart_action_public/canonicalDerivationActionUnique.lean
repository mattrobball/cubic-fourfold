module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.local_lift_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility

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
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))

include hi square in
/-- On each scheme étale chart `A` of `X`, for any coefficient-sheaf section `z` and
local lift `s`, there is a unique local lift `t` whose transported scheme map on every
admissible lifted chart `A'` with Cartesian comparison `cA` and compatible isomorphism
`φ : A'.V ≅ A₀'.V` satisfies the local perturbation equation for the differential map
associated to `z`. -/
theorem canonicalDerivationAction_existsUnique :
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
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let v := invariance.choose_spec.choose
    let v' := invariance.choose_spec.choose_spec.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (U : (Charts X)ᵒᵖ) (z : G.obj.obj U) (s : L.obj.obj U),
      let A := U.unop
      let A₀' := lift.functor.obj A
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        (((abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) U).symm z).toAdd)
      ∃! t : L.obj.obj U,
        ∀ (A' : Charts X') (cA : A.object.V ⟶ A'.object.V)
          (_ : IsPullback cA (v.app A) (v'.app A') j)
          (φ : A'.object.V ≅ A₀'.object.V)
          (_ : φ.hom ≫ v'.app A₀' = v'.app A')
          (_ : cA ≫ φ.hom = c.app A),
          let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ cA ≫ A'.chart.hom)
          let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
          let g := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ φ.hom ≫ s.val.left)
          let g' := AlgSpace.ofScheme.preimage (A'.chart.inv ≫ φ.hom ≫ t.val.left)
          ∀ (hA : jA ≫ πA' = πA ≫ i),
            let comparison : (Scheme.Modules.pullback πA).obj J ⟶
                (Scheme.Modules.pullback jA).obj (i.ker.comap πA').sheaf :=
              ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
                ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
                ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
                (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
            liftPerturbation q jA (i.ker.comap πA') fA g g' (θ ≫ comparison) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G invariance lift v v' c U z s A A₀' πA fA θ
  have hc := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  let jA₀ := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A₀'.chart.hom)
  let πA₀' := schemeChartToBase A₀' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
  let asScheme₀ (l : L.obj.obj U) := AlgSpace.ofScheme.preimage (A₀'.chart.inv ≫ l.val.left)
  have hinj₀ : Function.Injective asScheme₀ := by
    intro s₁ s₂ h
    have he := congrArg AlgSpace.ofScheme.map h
    dsimp only [asScheme₀] at he
    rw [Functor.map_preimage, Functor.map_preimage] at he
    exact Subtype.ext (Over.OverMorphism.ext ((cancel_epi A₀'.chart.inv).mp he))
  have hcompat₀ := localLift_chartCompatibility i hi b' q j π π' square f hf A
  let t₀ := squareZeroLiftTranslateSection i q b' jA₀ πA πA₀' fA asScheme₀ hinj₀ hcompat₀ θ s
  have ht₀_pert := squareZeroLiftTranslateSection_perturbation i q b' jA₀ πA πA₀' fA
    asScheme₀ hinj₀ hcompat₀ θ s
  have hθ_id := (pullback_id_conj_eq fA πA (HodgeAtoms.schemeDifferentialPair q).1 J θ).symm
  refine ⟨t₀, ?_, ?_⟩
  · intro A' cA _ φ hφv hφc jA πA' g g' hA comparison
    obtain ⟨_, ⟨_, hsqz, hker, hof, _⟩, ⟨w, hwj, hwπ, hwl⟩⟩ :=
      localLift_chartCompatibility_of_iso i hi b' q j π π' square f hf A A' cA φ hφv hφc
    have hg : jA ≫ g = fA := (hof s).1
    obtain ⟨g₁', hg₁'1, _, hg₁'p⟩ := squareZeroSchemeLift_translate q jA hsqz
      (i.ker.comap πA') hker fA g hg (θ ≫ comparison)
    have hwt : w.hom ≫ asScheme₀ t₀ = g₁' := by
      refine liftTranslate_baseChange i q πA πA₀' jA₀ hcompat₀.1.w (𝟙 A.U) w.hom jA
        (by rw [Category.id_comp, hwj])
        πA πA' (Category.id_comp πA) hwπ hA hsqz hker fA fA (Category.id_comp fA)
        (asScheme₀ s) (asScheme₀ t₀) g g₁'
        (hcompat₀.2.2.2.1 s).1 (hcompat₀.2.2.2.1 t₀).1 hg hg₁'1 (hwl s) θ θ hθ_id ?_ ?_
      · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
        exact ht₀_pert
      · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
        exact hg₁'p
    have hg'eq : g' = g₁' := (hwl t₀).symm.trans hwt
    rw [hg'eq]
    exact hg₁'p
  · intro t ht
    have ht_pert := ht A₀' (c.app A) (hc A) (Iso.refl _) (Category.id_comp _) (Category.comp_id _)
      hcompat₀.1.w
    have hid_l (l : L.obj.obj U) : (Iso.refl A₀'.object.V).hom ≫ l.val.left = l.val.left :=
      Category.id_comp l.val.left
    rw [hid_l s, hid_l t] at ht_pert
    apply hinj₀
    have heq : 𝟙 A₀'.U ≫ asScheme₀ t = asScheme₀ t₀ := by
      refine liftTranslate_baseChange i q πA πA₀' jA₀ hcompat₀.1.w (𝟙 A.U) (𝟙 A₀'.U) jA₀
        (by rw [Category.id_comp, Category.comp_id])
        πA πA₀' (Category.id_comp πA) (Category.id_comp πA₀') hcompat₀.1.w
        hcompat₀.2.1 hcompat₀.2.2.1 fA fA (Category.id_comp fA)
        (asScheme₀ s) (asScheme₀ t) (asScheme₀ s) (asScheme₀ t₀)
        (hcompat₀.2.2.2.1 s).1 (hcompat₀.2.2.2.1 t).1 (hcompat₀.2.2.2.1 s).1 (hcompat₀.2.2.2.1 t₀).1
        (Category.id_comp _) θ θ hθ_id ?_ ?_
      · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
        exact ht_pert
      · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
        exact ht₀_pert
    rw [Category.id_comp] at heq
    exact heq

include hi square in
/-- The sealed sectionwise canonical derivation translate: on each chart, the unique local
lift characterized by `canonicalDerivationAction_existsUnique` across all admissible lifted
charts and compatible comparisons. -/
def canonicalDerivationTranslate :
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
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
    ∀ (U : (Charts X)ᵒᵖ), G.obj.obj U → L.obj.obj U → L.obj.obj U := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G U z s
  exact (canonicalDerivationAction_existsUnique i hi b' q j π π' square f hf U z s).choose

include hi square in
/-- On each chart, the sealed translate `canonicalDerivationTranslate` satisfies the local
perturbation equation for the lifted chart baked into the local-lift sheaf. -/
theorem canonicalDerivationAction_unique_perturbation :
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
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let lift := invariance.choose
    let c := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (U : (Charts X)ᵒᵖ) (z : G.obj.obj U) (s : L.obj.obj U),
      let A := U.unop
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      let asScheme (l : L.obj.obj U) :=
        AlgSpace.ofScheme.preimage (A'.chart.inv ≫ l.val.left)
      let hA := (localLift_chartCompatibility i hi b' q j π π' square f hf A).1.w
      let comparison : (Scheme.Modules.pullback πA).obj J ⟶
          (Scheme.Modules.pullback jA).obj (i.ker.comap πA').sheaf :=
        ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackCongr hA.symm).app i.ker.sheaf).hom ≫
          ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
          (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')
      let θ := coefficientChartEquiv q (i ≫ b') J
        (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
        (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
        (((abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) U).symm z).toAdd)
      liftPerturbation q jA (i.ker.comap πA') fA (asScheme s)
        (asScheme (canonicalDerivationTranslate i hi b' q j π π' square f hf U z s))
        (θ ≫ comparison) := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G invariance lift c U z s A A' jA πA πA' fA asScheme hA comparison θ
  dsimp only [canonicalDerivationTranslate]
  have hpert := (canonicalDerivationAction_existsUnique i hi b' q j π π' square f hf U z s).choose_spec.1
    A' (c.app A) (invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 A)
    (Iso.refl _) (Category.id_comp _) (Category.comp_id _) hA
  have hid_l (l : L.obj.obj U) : (Iso.refl A'.object.V).hom ≫ l.val.left = l.val.left :=
    Category.id_comp l.val.left
  rw [hid_l s, hid_l (canonicalDerivationAction_existsUnique i hi b' q j π π' square f hf U z s).choose] at hpert
  exact hpert

include hi square in
/-- Choice independence of the canonical derivation translate: for any admissible witness
`(e, v₁, v'₁, c₁)` of `exists_algebraic_space_etale_nilpotent_thickening_lift j hj` and
any chart `A`, there exists an isomorphism `φ` identifying `(e.functor.obj A).object.V`
with the lifted chart of `L` over `X'` and compatible with the comparisons; for every
such `φ`, computing the translate with `squareZeroLiftTranslateSection` on
`(e.functor.obj A, c₁.app A)` equals the unique translate of
`canonicalDerivationAction_existsUnique`. -/
theorem canonicalDerivationAction_unique_choiceIndependent :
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
    let S := (ofAlgSpace X).toSchPseudofunctor
    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf S, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q (i ≫ b') J (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
        X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf
    let G := (abelianSheafToGrpSheaf (Et X)).obj ((SheafOfModules.toSheaf (O X)).obj M)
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
      ∀ (U : (Charts X)ᵒᵖ),
        let A := U.unop
        let A₀' := lift.functor.obj A
        let A' := e.functor.obj A
        let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c₁.app A ≫ A'.chart.hom)
        let πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
        let πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
        let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
        (∃ φ : A'.object.V ≅ A₀'.object.V,
          φ.hom ≫ v'.app A₀' = v'₁.app A' ∧ c₁.app A ≫ φ.hom = c.app A) ∧
        ∀ (φ : A'.object.V ≅ A₀'.object.V),
          φ.hom ≫ v'.app A₀' = v'₁.app A' →
          c₁.app A ≫ φ.hom = c.app A →
          let asScheme (l : L.obj.obj U) :=
            AlgSpace.ofScheme.preimage (A'.chart.inv ≫ φ.hom ≫ l.val.left)
          ∃ (hinj : Function.Injective asScheme)
            (hcompat : IsPullback jA πA πA' i ∧ IsSquareZeroThickening jA ∧
              jA.ker = i.ker.comap πA' ∧
              (∀ l, jA ≫ asScheme l = fA ∧ asScheme l ≫ q = πA' ≫ b') ∧
              (∀ (g : A'.U ⟶ Y), jA ≫ g = fA → g ≫ q = πA' ≫ b' → ∃ l, asScheme l = g)),
            ∀ (z : G.obj.obj U) (s : L.obj.obj U),
              squareZeroLiftTranslateSection i q b' jA πA πA' fA asScheme hinj hcompat
                (coefficientChartEquiv q (i ≫ b') J
                  (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
                  (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
                  (((abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) U).symm z).toAdd))
                s =
              canonicalDerivationTranslate i hi b' q j π π' square f hf U z s := by
  intro b p X₀ X₁ f₀ j₀ hj L S OS J M G underlying invariance lift v' c
    e v₁ v'₁ c₁ hv₁ hv'₁ hc₁ U A A₀' A' jA πA πA' fA
  let v := invariance.choose_spec.choose
  have hv := invariance.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hv' := invariance.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hv_eq : ∀ W, v₁.app W = v.app W := fun W => by
    ext1; exact (hv₁ W).trans (hv W).symm
  have hv'_eq : ∀ W, v'₁.app W = v'.app W := fun W => by
    ext1; exact (hv'₁ W).trans (hv' W).symm
  have hpbA : IsPullback (c₁.app A) (v.app A) (v'.app A') j := by
    rw [← hv_eq A, ← hv'_eq A']
    exact hc₁ A
  refine ⟨localLift_chartIso_exists j hj e v₁ v'₁ c₁ hv₁ hv'₁ hc₁ A, ?_⟩
  intro φ hφv hφc asScheme
  have hφv' : φ.hom ≫ v'.app A₀' = v'.app A' := hφv.trans (hv'_eq A')
  obtain ⟨hinj, hcompat, _⟩ :=
    localLift_chartCompatibility_of_iso i hi b' q j π π' square f hf A A' (c₁.app A) φ hφv' hφc
  refine ⟨hinj, hcompat, fun z s => ?_⟩
  let θ := coefficientChartEquiv q (i ≫ b') J
    (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf) X
    (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
    (((abelianSheafToGrpSheafObjEquiv ((SheafOfModules.toSheaf (O X)).obj M) U).symm z).toAdd)
  let t₁ := squareZeroLiftTranslateSection i q b' jA πA πA' fA asScheme hinj hcompat θ s
  let t₂ := canonicalDerivationTranslate i hi b' q j π π' square f hf U z s
  have ht₁ := squareZeroLiftTranslateSection_perturbation i q b' jA πA πA' fA asScheme hinj hcompat θ s
  have ht₂ : liftPerturbation q jA (i.ker.comap πA') fA (asScheme s) (asScheme t₂)
      (θ ≫ ((Scheme.Modules.pullbackComp πA i).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackCongr hcompat.1.w.symm).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackComp jA πA').app i.ker.sheaf).inv ≫
        (Scheme.Modules.pullback jA).map (i.ker.pullbackSheafHom πA')) := by
    dsimp only [t₂, canonicalDerivationTranslate]
    exact (canonicalDerivationAction_existsUnique i hi b' q j π π' square f hf U z s).choose_spec.1
      A' (c₁.app A) hpbA φ hφv' hφc hcompat.1.w
  have hθ_id := (pullback_id_conj_eq fA πA (HodgeAtoms.schemeDifferentialPair q).1 J θ).symm
  apply hinj
  have heq : 𝟙 A'.U ≫ asScheme t₁ = asScheme t₂ := by
    refine liftTranslate_baseChange i q πA πA' jA hcompat.1.w (𝟙 A.U) (𝟙 A'.U) jA
      (by rw [Category.id_comp, Category.comp_id])
      πA πA' (Category.id_comp πA) (Category.id_comp πA') hcompat.1.w
      hcompat.2.1 hcompat.2.2.1 fA fA (Category.id_comp fA)
      (asScheme s) (asScheme t₁) (asScheme s) (asScheme t₂)
      (hcompat.2.2.2.1 s).1 (hcompat.2.2.2.1 t₁).1 (hcompat.2.2.2.1 s).1 (hcompat.2.2.2.1 t₂).1
      (Category.id_comp _) θ θ hθ_id ?_ ?_
    · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
      exact ht₁
    · simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc]
      exact ht₂
  rw [Category.id_comp] at heq
  exact heq

end HodgeAtoms.Stack
