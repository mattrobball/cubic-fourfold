module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_overlap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.map_with_fixed_target
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The local comparison squares and moduli maps in the well-nigh affine gluing setup are
cartesian and induce compatible maps on pairwise overlaps. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_compatibility"]
theorem glueWellNighAffine_coarseSpaces_localCompatibility (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i, IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) (v i))
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (f i))))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M' : AlgSpace.{u})
    (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M')
    (hEt : ∀ i, MorphismProperty.presheaf @Etale (g i).hom)
    (hCovM : ∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom))
    (hLocal : ∀ i,
      let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
        HodgeAtoms.Stack.ofPresheafHom (g i).hom
      letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
        Pseudofunctor.StrongTrans.homCategory
      ∃ comm : (f i).vcomp π' ≅ (w i).vcomp gSt,
        (∀ (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
          pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
          ∃ z : (W i).toSchPseudofunctor.obj ⟨op L⟩,
            ∃ _e : ((f i).app ⟨op L⟩).toFunctor.obj z ≅ y,
            pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z) = uᵢ)) :
    (∀ i, IsTwoCartesian (f i) (w i) π'
      (HodgeAtoms.Stack.ofPresheafHom (g i).hom)) ∧
    ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A))
      (d : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ A),
      (∀ i,
        letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace A)) :=
          Pseudofunctor.StrongTrans.homCategory
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (d i).hom))
          ((f i).vcomp h))) →
      ∀ (i j : I) (L : Scheme.{u}) (uᵢ : L ⟶ U i) (uⱼ : L ⟶ U j),
        (g i).hom.app (op L) uᵢ = (g j).hom.app (op L) uⱼ →
          (d i).hom.app (op L) uᵢ = (d j).hom.app (op L) uⱼ := by
  classical
  suffices hcart : ∀ i, IsTwoCartesian (f i) (w i) π'
      (HodgeAtoms.Stack.ofPresheafHom (g i).hom) by
    refine ⟨hcart, ?_⟩
    intro A hA d hμ i j L uᵢ uⱼ hgj
    exact glueWellNighAffine_localOverlap X hX W hW V hV v hv f hf_et hf_sep hf_stab
      U hU w hw_init M' π' g hEt hLocal hcart A hA d hμ i j L uᵢ uⱼ hgj
  intro i
  · obtain ⟨comm, hlift⟩ := hLocal i
    refine ⟨{
      apex := (W i).toSchPseudofunctor
      fst := f i
      snd := w i
      comm := comm
      isGroupoidValued_source := X.isGroupoid
      isGroupoidValued_target := (ofAlgSpace M').isGroupoid
      isGroupoidValued_base := (schemeStack (U i)).isGroupoid
      isEquivalence := ?_
    }, rfl, HEq.rfl, HEq.rfl⟩
    intro b
    constructor
    · refine ⟨?_⟩
      intro z z' γ γ' hγ
      let L : Scheme.{u} := b.unop
      have hfst :
          ((f i).app ⟨op L⟩).toFunctor.map γ =
            ((f i).app ⟨op L⟩).toFunctor.map γ' :=
        congrArg CategoricalPullback.Hom.fst hγ
      have hbij :=
        (isStabilizerPreserving_iff (f i)).mp (hf_stab i) L z
      have hauto :
          ((f i).app ⟨op L⟩).toFunctor.map (γ ≫ inv γ') = 𝟙 _ := by
        simp [hfst]
      have hid : γ ≫ inv γ' = 𝟙 z :=
        hbij.1 (hauto.trans (((f i).app ⟨op L⟩).toFunctor.map_id z).symm)
      have hcancel := congrArg (fun δ : z ⟶ z => δ ≫ γ') hid
      simpa using hcancel
    · refine ⟨?_⟩
      intro z z' φ
      have hv' : IsRepresentableWith
          (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
            e.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v i) := by
        obtain ⟨hSource, hTarget, hRep⟩ := hv i
        refine ⟨hSource, hTarget, fun T t => ?_⟩
        obtain ⟨R, hR⟩ := hRep T t
        obtain ⟨Z, e, p, he, hFin, hFlat, hLfp, hSurj⟩ :=
          exists_scheme_cover_of_yoneda_map hR
        exact ⟨R, Z, e, p, he, hFin, hFlat, hLfp, hSurj⟩
      obtain ⟨γ, hγf, hγw⟩ :=
        glueWellNighAffine_localComparison_full X hX (W i) (hW i) (V i) (hV i) (v i) hv'
          (f i) (hf_et i) (hf_sep i) (hf_stab i) (U i) (hU i) (w i) (hw_init i)
          b z z' φ.fst φ.snd
      refine ⟨γ, ?_⟩
      ext
      · exact hγf
      · exact hγw
    · refine ⟨?_⟩
      intro y
      let L : Scheme.{u} := b.unop
      let uᵢ : L ⟶ U i := pt (yoneda.obj (U i)) y.snd
      have hM :
          pt M'.obj (((π').app ⟨op L⟩).toFunctor.obj y.fst) =
            pt M'.obj
              (((HodgeAtoms.Stack.ofPresheafHom (g i).hom).app ⟨op L⟩).toFunctor.obj y.snd) :=
        hom_eq M'.obj y.iso.hom
      have hG :
          pt M'.obj
              (((HodgeAtoms.Stack.ofPresheafHom (g i).hom).app ⟨op L⟩).toFunctor.obj y.snd) =
            (g i).hom.app (op L) uᵢ :=
        rfl
      obtain ⟨z, e, hz⟩ := hlift L y.fst uᵢ (hM.trans hG)
      let φU : ((w i).app ⟨op L⟩).toFunctor.obj z ⟶ y.snd :=
        homOfEq (yoneda.obj (U i)) hz
      have hIsoU : IsIso φU :=
        (HodgeAtoms.Stack.isGroupoid (yoneda.obj (U i)) L).all_isIso φU
      let eU : ((w i).app ⟨op L⟩).toFunctor.obj z ≅ y.snd := asIso φU
      exact ⟨z, ⟨CategoricalPullback.mkIso e eU (Subsingleton.elim _ _)⟩⟩

end HodgeAtoms.Stack
