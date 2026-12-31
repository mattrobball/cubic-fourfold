module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.perturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.chart_map

public section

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

/-- The structure maps of scheme charts of two algebraic spaces over schemes commute with a scheme map
of the charts as soon as the charts themselves do. -/
theorem schemeChartToBase_square {Z Z' : AlgSpace.{u}} {S S' : Scheme.{u}} (A : Charts Z)
    (A' : Charts Z') (c : Z' ⟶ Z) (ρ : Z ⟶ AlgSpace.ofScheme.obj S)
    (ρ' : Z' ⟶ AlgSpace.ofScheme.obj S') (α : S' ⟶ S)
    (hc : c ≫ ρ = ρ' ≫ AlgSpace.ofScheme.map α) (w : A'.U ⟶ A.U)
    (hw : AlgSpace.ofScheme.map w ≫ A.chart.inv ≫
        (⟨homOfStrongTrans A.object.v⟩ : A.object.V ⟶ Z) =
      A'.chart.inv ≫ (⟨homOfStrongTrans A'.object.v⟩ : A'.object.V ⟶ Z') ≫ c) :
    w ≫ schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom ρ.hom) =
      schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom ρ'.hom) ≫ α := by
  apply AlgSpace.ofScheme.map_injective
  rw [Functor.map_comp, Functor.map_comp, ofScheme_map_schemeChartToBase,
    ofScheme_map_schemeChartToBase]
  have h := congrArg (· ≫ ρ) hw
  simp only [Category.assoc] at h ⊢
  rw [h, hc]

variable {B T T' Tn Y : Scheme.{u}}
    (i : T ⟶ T') (hi : IsSquareZeroThickening i) (b' : T' ⟶ B)
    (i' : T ⟶ Tn) (hi' : IsSquareZeroThickening i') (bn : Tn ⟶ B)
    (α : Tn ⟶ T') (ha : i' ≫ α = i) (hb : α ≫ b' = bn)
    (q : Y ⟶ B)
    {X X' Xn : AlgSpace.{u}} (j : X ⟶ X') (jn : X ⟶ Xn) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T') (πn : Xn ⟶ AlgSpace.ofScheme.obj Tn)
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (sqn : IsPullback jn π πn (AlgSpace.ofScheme.map i'))
    (fl : HoldsViaSome @Flat π'.hom) (fln : HoldsViaSome @Flat πn.hom)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (hfn : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i' ≫ bn))
    (c : Xn ⟶ X') (hjc : jn ≫ c = j) (hcπ : c ≫ π' = πn ≫ AlgSpace.ofScheme.map α)

include hi sq in
/-- A section of the sheaf of local lifts of a square-zero extension is determined, on each chart, by the
map of schemes it gives on the lifted chart. -/
theorem localLift_eq_of_asScheme :
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' sq
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let G := (exists_algebraic_space_etale_nilpotent_thickening_lift j hj).choose.functor
    ∀ (A : Charts X) (s t : L.obj.obj (op A)),
      (AlgSpace.ofScheme.preimage ((G.obj A).chart.inv ≫ s.val.left) : (G.obj A).U ⟶ Y) =
        AlgSpace.ofScheme.preimage ((G.obj A).chart.inv ≫ t.val.left) → s = t := by
  intro p X₀ X₁ f₀ j₀ hj L G
  exact localLift_asScheme_injective p f₀ j₀ hj

include hi hi' hb sq sqn hjc hcπ in
/-- Let a square-zero thickening of a base map to another one, and let the thickenings of an algebraic
space over them be compatible. Precomposition with the maps of the lifted scheme charts is a map from the
sheaf of local lifts over the target thickening to the sheaf of local lifts over the source thickening. -/
theorem exists_localLift_map :
    let p := AlgSpace.ofScheme.map q
    let X₀ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    let X₁ : Over (AlgSpace.ofScheme.obj B) := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
    let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
    let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
      change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sq.w])
    let hj := squareZeroBaseChange_nilpotent i hi j π π' sq
    let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
    let X₀n : Over (AlgSpace.ofScheme.obj B) := Over.mk (π ≫ AlgSpace.ofScheme.map (i' ≫ bn))
    let X₁n : Over (AlgSpace.ofScheme.obj B) := Over.mk (πn ≫ AlgSpace.ofScheme.map bn)
    let f₀n : X₀n ⟶ Over.mk p := Over.homMk f hfn
    let j₀n : X₀n ⟶ X₁n := Over.homMk jn (by
      change jn ≫ πn ≫ AlgSpace.ofScheme.map bn = π ≫ AlgSpace.ofScheme.map (i' ≫ bn)
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, sqn.w])
    let hjn := squareZeroBaseChange_nilpotent i' hi' jn π πn sqn
    let Ln := algebraicSpaceLocalLiftSheaf p f₀n j₀n hjn
    let invO := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
    let invN := exists_algebraic_space_etale_nilpotent_thickening_lift jn hjn
    let GO := invO.choose.functor
    let GN := invN.choose.functor
    let cO := invO.choose_spec.choose_spec.choose_spec.choose
    let cN := invN.choose_spec.choose_spec.choose_spec.choose
    ∃ (w : ∀ A : Charts X, (GN.obj A).U ⟶ (GO.obj A).U) (ψ : L ⟶ Ln),
      (∀ A : Charts X,
        AlgSpace.ofScheme.preimage (A.chart.inv ≫ cN.app A ≫ (GN.obj A).chart.hom) ≫ w A =
          AlgSpace.ofScheme.preimage (A.chart.inv ≫ cO.app A ≫ (GO.obj A).chart.hom)) ∧
      (∀ A : Charts X,
        w A ≫ schemeChartToBase (GO.obj A) (HodgeAtoms.Stack.ofPresheafHom π'.hom) =
          schemeChartToBase (GN.obj A) (HodgeAtoms.Stack.ofPresheafHom πn.hom) ≫ α) ∧
      ∀ (A : Charts X) (s : L.obj.obj (op A)),
        (AlgSpace.ofScheme.preimage
            ((GN.obj A).chart.inv ≫ (ψ.hom.app (op A) s).val.left) : (GN.obj A).U ⟶ Y) =
          w A ≫ AlgSpace.ofScheme.preimage ((GO.obj A).chart.inv ≫ s.val.left) := by
  intro p X₀ X₁ f₀ j₀ hj L X₀n X₁n f₀n j₀n hjn Ln invO invN GO GN cO cN
  have hO := localLift_chartCompatibility i hi b' q j π π' sq f hf
  have hN := localLift_chartCompatibility i' hi' bn q jn π πn sqn f hfn
  obtain ⟨w, hw₁, hw₂, hw₃⟩ := exists_chartMap_of_thickening j jn c hjc hj hjn
    (fun A => (hN A).2.1)
  have hwπ : ∀ A : Charts X,
      w A ≫ schemeChartToBase (GO.obj A) (HodgeAtoms.Stack.ofPresheafHom π'.hom) =
        schemeChartToBase (GN.obj A) (HodgeAtoms.Stack.ofPresheafHom πn.hom) ≫ α := fun A =>
    schemeChartToBase_square (GO.obj A) (GN.obj A) c π' πn α hcπ (w A) (hw₂ A)
  have hex : ∀ (A : Charts X) (s : L.obj.obj (op A)), ∃ l : Ln.obj.obj (op A),
      (AlgSpace.ofScheme.preimage ((GN.obj A).chart.inv ≫ l.val.left) : (GN.obj A).U ⟶ Y) =
        w A ≫ AlgSpace.ofScheme.preimage ((GO.obj A).chart.inv ≫ s.val.left) := fun A s =>
    (hN A).2.2.2.2 _
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hw₁ A)).trans ((hO A).2.2.2.1 s).1))
      ((Category.assoc _ _ _).trans ((congrArg (w A ≫ ·) ((hO A).2.2.2.1 s).2).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ b') (hwπ A)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hb))))))
  choose l hl using hex
  have hnat : ∀ {A C : Charts X} (r : C ⟶ A) (s : L.obj.obj (op A)),
      l C (L.obj.map r.op s) = Ln.obj.map r.op (l A s) := fun {A C} r s => by
    refine localLift_asScheme_injective p f₀n j₀n hjn C _ _ ?_
    refine (hl C _).trans ?_
    refine (congrArg (w C ≫ ·) (localLift_restrict_asScheme p f₀ j₀ hj r s).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (hw₃ r).symm).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (hl A s).symm).trans ?_
    exact localLift_restrict_asScheme p f₀n j₀n hjn r (l A s)
  refine ⟨w, ⟨{ app := fun A => ↾(l A.unop), naturality := fun A C r => ?_ }⟩, hw₁, hwπ,
    fun A s => hl A s⟩
  ext s
  exact hnat r.unop s

include ha hb hjc hcπ in
/-- Let a square-zero thickening of a base map to another one, compatibly with thickenings of an algebraic
space over them. The maps of local lifts carry the action of the sections of the coefficient sheaf to
the action through the map of coefficients induced by the map of ideals. -/
theorem exists_canonicalDerivationPseudoTorsor_map
    (κ : (Scheme.Modules.pullback α).obj i.ker.sheaf ⟶ i'.ker.sheaf)
    (hκ : κ ≫ i'.ker.sheafι = i.ker.pullbackSheafHom α ≫ (i.ker.comap α).sheafι) :
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let Jn := (Scheme.Modules.pullback i').obj i'.ker.sheaf
    let hJ := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
    let hJn := Scheme.Modules.isQuasicoherent_pullback i' i'.ker.sheaf
    let F := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i ≫ b') J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
    let Fn := (SheafOfModules.toSheaf (O X)).obj
      (coefficientSheaf q (i' ≫ bn) Jn hJn X (π ≫ AlgSpace.ofScheme.map (i' ≫ bn)) π rfl f hfn)
    let v : J ⟶ Jn := (Scheme.Modules.pullbackCongr ha.symm).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp i' α).inv.app i.ker.sheaf ≫ (Scheme.Modules.pullback i').map κ
    ∀ φ : F ⟶ Fn,
      (∀ (U : Charts X) (D : F.obj.obj (op U)),
        coefficientChartEquiv q (i' ≫ bn) Jn hJn X
            (π ≫ AlgSpace.ofScheme.map (i' ≫ bn)) π rfl f hfn U (φ.hom.app (op U) D) =
          coefficientChartEquiv q (i ≫ b') J hJ X
              (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf U D ≫
            (Scheme.Modules.pullback
              (schemeChartToBase U (HodgeAtoms.Stack.ofPresheafHom π.hom))).map v) →
      ∃ ψ : (canonicalDerivationPseudoTorsor i hi b' q j π π' sq fl f hf).sheaf ⟶
          (canonicalDerivationPseudoTorsor i' hi' bn q jn π πn sqn fln f hfn).sheaf,
        ∀ (U : (Charts X)ᵒᵖ) (a : ((abelianSheafToGrpSheaf (Et X)).obj F).obj.obj U)
          (s : (canonicalDerivationPseudoTorsor i hi b' q j π π' sq fl f hf).sheaf.obj.obj U),
          ψ.hom.app U (a • s) =
            (((abelianSheafToGrpSheaf (Et X)).map φ).hom.app U a) • ψ.hom.app U s := by
  intro J Jn hJ hJn F Fn v φ hφ
  have hle : i.ker.comap α ≤ i'.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, ha]
  have hO := localLift_chartCompatibility i hi b' q j π π' sq f hf
  have hN := localLift_chartCompatibility i' hi' bn q jn π πn sqn f hfn
  obtain ⟨eO, heO⟩ := canonicalDerivationPseudoTorsor_exists_iso_localLift i hi b' q j π π' sq fl f hf
  obtain ⟨eN, heN⟩ :=
    canonicalDerivationPseudoTorsor_exists_iso_localLift i' hi' bn q jn π πn sqn fln f hfn
  obtain ⟨w, ψL, hw₁, hwπ, hψ⟩ := exists_localLift_map i hi b' i' hi' bn α hb q j jn π π' πn sq sqn f
    hf hfn c hjc hcπ
  have hcancel : ∀ (U : (Charts X)ᵒᵖ) x, eN.hom.hom.app U (eN.inv.hom.app U x) = x := fun U x =>
    congrArg (fun g => g.hom.app U x) eN.inv_hom_id
  have hcancel' : ∀ (U : (Charts X)ᵒᵖ) x, eN.inv.hom.app U (eN.hom.hom.app U x) = x := fun U x =>
    congrArg (fun g => g.hom.app U x) eN.hom_inv_id
  refine ⟨eO.hom ≫ ψL ≫ eN.inv, fun U a s => ?_⟩
  obtain ⟨A⟩ := U
  let s' := (eO.hom ≫ ψL ≫ eN.inv).hom.app (op A) s
  have hs' : eN.hom.hom.app (op A) s' = ψL.hom.app (op A) (eO.hom.hom.app (op A) s) :=
    hcancel (op A) _
  let an := ((abelianSheafToGrpSheaf (Et X)).map φ).hom.app (op A) a
  have key : ψL.hom.app (op A) (eO.hom.hom.app (op A) (a • s)) =
      eN.hom.hom.app (op A) (an • s') := by
    refine localLift_eq_of_asScheme i' hi' bn q jn π πn sqn f hfn A _ _ ?_
    refine (hψ A _).trans ?_
    have hbase := (hO A).1.w
    have hbase' := (hN A).1.w
    have hg := congrArg (fun l => AlgSpace.ofScheme.preimage
      (((exists_algebraic_space_etale_nilpotent_thickening_lift jn
        (squareZeroBaseChange_nilpotent i' hi' jn π πn sqn)).choose.functor.obj A).chart.inv ≫
          l.val.left)) hs'
    have hB := heN A s' an hbase'
    have hθ : coefficientChartEquiv q (i' ≫ bn) Jn hJn X
        (π ≫ AlgSpace.ofScheme.map (i' ≫ bn)) π rfl f hfn A
          (((abelianSheafToGrpSheafObjEquiv Fn (op A)).symm an).toAdd) =
        coefficientChartEquiv q (i ≫ b') J hJ X
            (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
            (((abelianSheafToGrpSheafObjEquiv F (op A)).symm a).toAdd) ≫
          (Scheme.Modules.pullback
            (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom))).map v := by
      rw [← hφ]
      refine congrArg _ ?_
      have h := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ (op A)
        ((abelianSheafToGrpSheafObjEquiv F (op A)).symm a)
      rw [MulEquiv.apply_symm_apply] at h
      exact congrArg Multiplicative.toAdd ((MulEquiv.symm_apply_eq _).mpr h)
    have hg' := hg.trans (hψ A _)
    beta_reduce at hg' hB
    rw [hθ, hg'] at hB
    exact liftTranslate_changeIdeal q i i' α ha κ hκ _ _ _ hbase _ _ hbase' (hN A).2.1 (hN A).2.2.1
      (w A) (hw₁ A) (hwπ A) hle _ _ _ _ ((hO A).2.2.2.1 _).1 ((hO A).2.2.2.1 _).1
      ((hN A).2.2.2.1 _).1 _ (heO A s a hbase) hB
  exact (congrArg (eN.inv.hom.app (op A)) key).trans (hcancel' (op A) _)

end HodgeAtoms.Stack
