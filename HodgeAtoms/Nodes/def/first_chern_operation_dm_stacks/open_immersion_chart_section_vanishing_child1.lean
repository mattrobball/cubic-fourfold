module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_base_change_etale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_lift_etale
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale

public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma udEq' {F : SchemePresheaf.{u}} {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b} (k : x ⟶ y) : x = y := by
  have h := hom_eq F k
  cases x with | up x =>
  cases y with | up y =>
  cases x; cases y
  exact congrArg (fun z => ULift.up (Discrete.mk z)) h

private lemma udSub' {F : SchemePresheaf.{u}} {b : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj b} (f g : x ⟶ y) : f = g :=
  @Subsingleton.elim _ (inferInstanceAs (Subsingleton (x.down ⟶ y.down))) f g

/-- Fibre-product chart over X: the chart `U'` of `V` pulls back along the equivalence
`X ×_Y V ≃ V` to a representable étale morphism `w : h_{U'.V} ⟶ X` whose scheme points lie over
`fPts ⁻¹' B` and with `w ≫ φ ≅ U'.v ≫ j`. For arbitrary stacks in groupoids and `j`
representable étale. -/
@[blueprint "open_immersion_chart_section_vanishing_child1"]
theorem openImmersionChartSectionVanishing_child1
    {X Y V : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y)
    (j : StackInGroupoids.Hom V Y)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hEq : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app ⟨b⟩).toFunctor.IsEquivalence)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (jPts : dmFiniteTypeProperStacks.points V → dmFiniteTypeProperStacks.points Y)
    (hjPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) V) (s : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t j) s)
    (B : Set (dmFiniteTypeProperStacks.points Y))
    (U' : AlgebraicSpaceEtaleObject V.toSchPseudofunctor)
    (hU'B : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
      jPts (dmFiniteTypeProperStacks.pointOfScheme V T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) t) ∈ B) :
    ∃ (w : (ofAlgSpace U'.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) w),
      (∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ U'.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) w) t ∈
            fPts ⁻¹' B) ∧
      Nonempty (w ≫ φ ≅ U'.v ≫ j) := by
  have h_et : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.vcomp U'.v j) :=
    compositionRepresentableEtale U'.v j U'.isEtale hj
  let UY : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨U'.V, Pseudofunctor.StrongTrans.vcomp U'.v j, h_et⟩
  have hπ2et : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} UY.v φ) :=
    etaleBaseChange_snd_representableEtale φ UY
  have hπ1eq : ∀ T : Scheme.{u},
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} UY.v φ).app (.mk (op T))).toFunctor.IsEquivalence := by
    intro T
    let F := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} UY.v φ).app (.mk (op T))).toFunctor
    have := hEq (op T)
    let E := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ j).app (.mk (op T))).toFunctor.asEquivalence
    have : F.EssSurj := ⟨fun u => by
      let v := (U'.v.app ⟨op T⟩).toFunctor.obj u
      let z := E.inverse.obj v
      let ε : z.snd ≅ v := E.counitIso.app v
      refine ⟨⟨u, z.fst, (z.iso ≪≫ (j.app ⟨op T⟩).toFunctor.mapIso ε).symm⟩, ⟨Iso.refl u⟩⟩⟩
    have hFF : ∀ (z₁ z₂ : CategoricalPullback (UY.v.app ⟨op T⟩).toFunctor (φ.app ⟨op T⟩).toFunctor)
        (k : F.obj z₁ ⟶ F.obj z₂), ∃! m : z₁ ⟶ z₂, F.map m = k := by
      intro z₁ z₂ k
      have hu : z₁.fst = z₂.fst := udEq' k
      rcases z₁ with ⟨u₁, x₁, α₁⟩
      rcases z₂ with ⟨u₂, x₂, α₂⟩
      dsimp only at hu
      subst hu
      let p₁ : CategoricalPullback (φ.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor :=
        ⟨x₁, (U'.v.app ⟨op T⟩).toFunctor.obj u₁, α₁.symm⟩
      let p₂ : CategoricalPullback (φ.app ⟨op T⟩).toFunctor (j.app ⟨op T⟩).toFunctor :=
        ⟨x₂, (U'.v.app ⟨op T⟩).toFunctor.obj u₁, α₂.symm⟩
      let mp : p₁ ⟶ p₂ := E.fullyFaithfulFunctor.preimage (X := p₁) (Y := p₂) (𝟙 _)
      have hmp_snd : mp.snd = 𝟙 ((U'.v.app ⟨op T⟩).toFunctor.obj u₁) :=
        E.fullyFaithfulFunctor.map_preimage (X := p₁) (Y := p₂) (𝟙 _)
      have hmp_w : (UY.v.app ⟨op T⟩).toFunctor.map (𝟙 u₁) ≫ α₂.hom =
          α₁.hom ≫ (φ.app ⟨op T⟩).toFunctor.map mp.fst := by
        have hw := mp.w
        dsimp only [p₁, p₂, Iso.symm_hom] at hw
        rw [hmp_snd, (j.app ⟨op T⟩).toFunctor.map_id] at hw
        have hw' : (φ.app ⟨op T⟩).toFunctor.map mp.fst ≫ α₂.inv = α₁.inv :=
          hw.trans (Category.comp_id _)
        rw [(UY.v.app ⟨op T⟩).toFunctor.map_id, Category.id_comp]
        have hstep := congrArg (α₁.hom ≫ · ≫ α₂.hom) hw'
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at hstep
        exact hstep.symm
      let m0 : (⟨u₁, x₁, α₁⟩ : CategoricalPullback (UY.v.app ⟨op T⟩).toFunctor (φ.app ⟨op T⟩).toFunctor) ⟶
          ⟨u₁, x₂, α₂⟩ := ⟨𝟙 u₁, mp.fst, hmp_w⟩
      refine ⟨m0, udSub' _ _, fun m _ => ?_⟩
      apply CategoricalPullback.hom_ext (udSub' _ _)
      have hm1 : m.fst = 𝟙 u₁ := udSub' _ _
      have hm_w : (φ.app ⟨op T⟩).toFunctor.map m.snd ≫ p₂.iso.hom =
          p₁.iso.hom ≫ (j.app ⟨op T⟩).toFunctor.map (𝟙 ((U'.v.app ⟨op T⟩).toFunctor.obj u₁)) := by
        have hw := m.w
        rw [hm1, (UY.v.app ⟨op T⟩).toFunctor.map_id, Category.id_comp] at hw
        rw [(j.app ⟨op T⟩).toFunctor.map_id]
        have hstep := congrArg (α₁.inv ≫ · ≫ α₂.inv) hw
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at hstep
        exact hstep.symm.trans (Category.comp_id _).symm
      let pm : p₁ ⟶ p₂ := ⟨m.snd, 𝟙 _, hm_w⟩
      have hpm : pm = mp := E.functor.map_injective (by
        change 𝟙 ((U'.v.app ⟨op T⟩).toFunctor.obj u₁) = E.functor.map mp
        exact hmp_snd.symm)
      exact congrArg CategoricalPullback.Hom.fst hpm
    have : F.Full := ⟨fun {z₁ z₂} k => ⟨(hFF z₁ z₂ k).choose, (hFF z₁ z₂ k).choose_spec.1⟩⟩
    have : F.Faithful := ⟨fun {z₁ z₂} m₁ m₂ hm =>
      ((hFF z₁ z₂ (F.map m₁)).choose_spec.2 m₁ rfl).trans
        ((hFF z₁ z₂ (F.map m₁)).choose_spec.2 m₂ hm.symm).symm⟩
    exact {}
  obtain ⟨w, hIso, hw, _⟩ := liftEtale_of_baseChange_equivalence φ UY hπ1eq hπ2et
  refine ⟨w, hw, ?_, ⟨hIso⟩⟩
  intro T g t
  change fPts (dmFiniteTypeProperStacks.pointOfScheme X T
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) w) t) ∈ B
  rw [hfPtsEq]
  have ofObj_iso : ∀ {z z' : Y.toSchPseudofunctor.obj (.mk (op T))}
      (i : z ≅ z'), StackPoints.ofObj z t = StackPoints.ofObj z' t := by
    intro z z' i
    apply Quot.sound
    exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
      ⟨(Y.toSchPseudofunctor.map (𝟙 (Spec (T.residueField t))).op.toLoc).toFunctor.mapIso
        ((Y.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.mapIso i)⟩⟩
  let hIsoApp : ((Pseudofunctor.StrongTrans.vcomp w φ).app ⟨op T⟩).toFunctor ≅
      ((Pseudofunctor.StrongTrans.vcomp U'.v j).app ⟨op T⟩).toFunctor :=
    Cat.Hom.toNatIso (Iso.mk (hIso.hom.as.app ⟨op T⟩) (hIso.inv.as.app ⟨op T⟩)
      (congrArg (fun m => m.as.app ⟨op T⟩) hIso.hom_inv_id)
      (congrArg (fun m => m.as.app ⟨op T⟩) hIso.inv_hom_id))
  have hpt : dmFiniteTypeProperStacks.pointOfScheme Y T
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) w) φ) t =
      dmFiniteTypeProperStacks.pointOfScheme Y T
        (Pseudofunctor.StrongTrans.vcomp
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) U'.v) j) t :=
    ofObj_iso (hIsoApp.app
      (((HodgeAtoms.Stack.ofPresheafHom g.hom).app ⟨op T⟩).toFunctor.obj
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨𝟙 T⟩⟩)))
  rw [hpt, ← hjPtsEq]
  exact hU'B T g t

end HodgeAtoms.Stack
