module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The affine-base case of fullness for the local comparison functor. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine"]
theorem glueWellNighAffine_localComparison_full_affine (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (f : StackInGroupoids.Hom W X)
    (hf_et : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hf_sep : IsRepresentableWith IsSeparatedHom f)
    (hf_stab : IsStabilizerPreserving f)
    (U : Scheme.{u})
    (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (b : Scheme.{u}ᵒᵖ)
    (hb : IsAffine b.unop)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩)
    (α : (f.app ⟨b⟩).toFunctor.obj z ⟶ (f.app ⟨b⟩).toFunctor.obj z')
    (β : (w.app ⟨b⟩).toFunctor.obj z ⟶ (w.app ⟨b⟩).toFunctor.obj z') :
    ∃ γ : z ⟶ z',
      (f.app ⟨b⟩).toFunctor.map γ = α ∧
      (w.app ⟨b⟩).toFunctor.map γ = β := by
  obtain ⟨B', p, -, -, -, hpflat, hplfp, hpsurj, -, -, γ', hγ'⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_afterCover X hX W hW V hV v hv
      f hf_et hf_sep hf_stab U hU w hw_init b hb z z' α (hom_eq (yoneda.obj U) β)
  have hcompat : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ b.unop) (f₁ f₂ : Y ⟶ B')
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      (W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z').hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ =
        (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
          (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ' := by
    intro Y q f₁ f₂ hf₁ hf₂
    -- The descent isomorphism of an object `t`, conjugated by `f`.
    have htd : ∀ t : W.toSchPseudofunctor.obj ⟨b⟩,
        (Pseudofunctor.StrongTrans.mapPullHom f)
            ((CategoryTheory.Pseudofunctor.DescentData.ofObj
              (f := fun _ : Unit => p) t).hom
              (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)
          = (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
                (f.naturalityObjIso p.op.toLoc t).hom ≫
              (CategoryTheory.Pseudofunctor.DescentData.ofObj
                (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj t)).hom
                (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
              (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
                (f.naturalityObjIso p.op.toLoc t).inv := by
      intro t
      have key := f.map_naturality_comp_mapComp'_inv_comp_mapComp'_hom p p t q f₁ f₂
        (by rw [← hf₁]; rfl) (by rw [← hf₂]; rfl)
      rw [CategoryTheory.Pseudofunctor.DescentData.ofObj_hom,
        CategoryTheory.Pseudofunctor.DescentData.ofObj_hom]
      apply (cancel_mono ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
        (f.naturalityObjIso p.op.toLoc t).hom)).mp
      erw [Pseudofunctor.StrongTrans.mapPullHom_comp] at key
      erw [Pseudofunctor.StrongTrans.mapPullHom_comp]
      simp only [CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_inv] at key ⊢
      erw [← key]
      have hcancel : (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
              ((f.naturality p.op.toLoc).inv.toNatTrans.app t) ≫
            (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
              ((f.naturality p.op.toLoc).hom.toNatTrans.app t) = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp,
          CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id]
      symm
      repeat erw [CategoryTheory.Category.assoc]
      erw [hcancel, CategoryTheory.Category.comp_id]
      rfl
    -- The two ways of pulling `α` back to `Y` agree, by the descent-data
    -- commutation for the image of `α` under `toDescentData` in `X`.
    have hcommX := ((X.toSchPseudofunctor.toDescentData
      (fun _ : Unit => p)).map α).comm (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂
    simp only [CategoryTheory.Pseudofunctor.toDescentData_map_hom] at hcommX
    have e1 : (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
          ((f.app ⟨op B'⟩).toFunctor.map γ') ≫
        (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
          (f.naturalityObjIso p.op.toLoc z').hom
        = (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
            (f.naturalityObjIso p.op.toLoc z).hom ≫
          (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α) := by
      rw [hγ']
      simp only [CategoryTheory.Functor.map_comp]
      simp only [← CategoryTheory.Functor.map_comp]
      congr 1
      erw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have e2 : (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
          (f.naturalityObjIso p.op.toLoc z).inv ≫
        (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
          ((f.app ⟨op B'⟩).toFunctor.map γ')
        = (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
            ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α) ≫
          (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map
            (f.naturalityObjIso p.op.toLoc z').inv := by
      rw [hγ']
      simp only [CategoryTheory.Functor.map_comp]
      simp only [← CategoryTheory.Functor.map_comp]
      congr 1
      erw [← CategoryTheory.Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have ht : (Pseudofunctor.StrongTrans.mapPullHom f)
          ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
            (CategoryTheory.Pseudofunctor.DescentData.ofObj
              (f := fun _ : Unit => p) z').hom
              (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)
        = (Pseudofunctor.StrongTrans.mapPullHom f)
          ((CategoryTheory.Pseudofunctor.DescentData.ofObj
              (f := fun _ : Unit => p) z).hom
              (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
            (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ') := by
      erw [(Pseudofunctor.StrongTrans.mapPullHom_comp f)
          ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ')
          ((CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z').hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂),
        (Pseudofunctor.StrongTrans.mapPullHom_comp f)
          ((CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z).hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)
          ((W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ'),
        htd z', htd z]
      simp only [Pseudofunctor.StrongTrans.mapPullHom_map]
      calc (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map ((f.app ⟨op B'⟩).toFunctor.map γ') ≫ ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z').hom ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z')).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂) ≫ (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z').inv)
          = (((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom ≫ (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α)) ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z')).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ≫ (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z').inv := by
            simp only [← CategoryTheory.Category.assoc, e1]
            erw [← CategoryTheory.Category.assoc]
        _ = (((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ≫ (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α)) ≫ (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z').inv := by
            erw [CategoryTheory.Category.assoc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom) ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α)) (((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z')).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)), hcommX,
              ← CategoryTheory.Category.assoc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom) (((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α))]
            rfl
        _ = ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂) ≫ (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).inv) ≫ ((Pseudofunctor.StrongTrans.mapPullHom f) ((W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ')) := by
            erw [CategoryTheory.Category.assoc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α)) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z').inv), ← e2,
              ← CategoryTheory.Category.assoc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom ≫ ((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).inv) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map ((f.app ⟨op B'⟩).toFunctor.map γ')),
              CategoryTheory.Category.assoc ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).hom) (((CategoryTheory.Pseudofunctor.DescentData.ofObj (f := fun _ : Unit => p) ((f.app ⟨b⟩).toFunctor.obj z)).hom (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)) ((X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map (f.naturalityObjIso p.op.toLoc z).inv),
            (Pseudofunctor.StrongTrans.mapPullHom_map f) γ' f₂]
    apply glueWellNighAffine_localComparison_full_affine_liftX_unique f hf_stab (op Y)
    have e₁ := (f.mapPullHom_eq_map_iff
      ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
        (CategoryTheory.Pseudofunctor.DescentData.ofObj
          (f := fun _ : Unit => p) z').hom
          (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂)
      ((Pseudofunctor.StrongTrans.mapPullHom f)
        ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z').hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂))).mp rfl
    have e₂ := (f.mapPullHom_eq_map_iff
      ((CategoryTheory.Pseudofunctor.DescentData.ofObj
          (f := fun _ : Unit => p) z).hom
          (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
        (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γ')
      ((Pseudofunctor.StrongTrans.mapPullHom f)
        ((W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γ' ≫
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) z').hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂))).mp ht.symm
    erw [e₁, e₂]
    rfl
  obtain ⟨γ, hγpull⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_descent p hpflat hplfp hpsurj z z' γ'
      hcompat
  refine ⟨γ, ?_, ?_⟩
  · have hXpre : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
      X.isStack.toIsPrestack
    have hcov : Sieve.ofArrows (fun _ : Unit => B') (fun _ => p) ∈
        Scheme.fppfTopology b.unop := by
      have hpre : Presieve.ofArrows (fun _ : Unit => B') (fun _ => p) ∈
          Scheme.fppfPrecoverage b.unop :=
        (Scheme.ofArrows_mem_precoverage_iff _).2
          ⟨fun t => by
            obtain ⟨y, hy⟩ := p.surjective t
            exact ⟨Unit.unit, y, hy⟩, fun _ => ⟨hpflat, hplfp⟩⟩
      exact Precoverage.generate_mem_toGrothendieck hpre
    apply hom_ext_of_cover X.toSchPseudofunctor Scheme.fppfTopology hXpre
      (fun _ : Unit => B') (fun _ => p) hcov
    intro k
    have hnat :=
      CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality f p.op.toLoc γ
    rw [hγpull, hγ'] at hnat
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hnat
    exact (cancel_epi (f.naturalityObjIso p.op.toLoc z).hom).mp hnat.symm
  · haveI : Subsingleton ((w.app ⟨b⟩).toFunctor.obj z ⟶ (w.app ⟨b⟩).toFunctor.obj z') :=
      instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj U) _ _
    exact Subsingleton.elim _ _

end HodgeAtoms.Stack
