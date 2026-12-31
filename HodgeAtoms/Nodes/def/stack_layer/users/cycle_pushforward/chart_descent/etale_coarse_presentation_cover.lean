module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_cover_of_finite_inertia
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A separated finite-type Deligne--Mumford stack with finite inertia over a locally Noetherian
scheme admits a jointly surjective family of representable, separated, étale, stabilizer-preserving
charts from well-nigh affine algebraic stacks over the base, each with an affine categorical moduli
scheme locally of finite type over the base (Stacks Project, Tags 0DUL, 0DUP, 0DUR, 0DUS, 0DU6;
Conrad, Theorem 1.1(1)). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_coarse_presentation.cover"]
theorem etaleCoarsePresentation_cover {S : Scheme.{u}} [IsLocallyNoetherian S]
    (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hI : HasFiniteInertia X.X.toSchPseudofunctor) :
    ∃ (I : Type u)
      (W : I → StackOver S)
      (g : ∀ i, StackOver.Hom (W i) X)
      (U : I → Over S)
      (hLocFT : ∀ i, LocallyOfFiniteType (U i).hom)
      (V : I → Scheme.{u})
      (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i).X)
      (hAffV : ∀ i, IsAffine (V i))
      (hWNA : ∀ i, IsRepresentableWith
        (fun F T q =>
          ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
            e.hom ≫ q = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (v i))
      (hAffU : ∀ i, IsAffine (U i).left)
      (f : ∀ i, StackOver.Hom (W i) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj (U i)))),
      (∀ i, IsAlgebraicStack (W i).X) ∧
      (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (g i).left) ∧
      (∀ i, IsRepresentableWith IsSeparatedHom (g i).left) ∧
      (∀ i, IsStabilizerPreserving (g i).left) ∧
      (∀ x : dmFiniteTypeProperStacks.points X.X,
        ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (g i).left))) ∧
      (∀ i (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom (W i).X (ofAlgSpace A)),
        ∃! φ : AlgSpace.ofScheme.obj (U i).left ⟶ A,
          (f i).left.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) = ψ) := by
  classical
  -- A smooth atlas of `X.X`, obtained from `IsDeligneMumford`; index the cover by it.
  obtain ⟨A⟩ := hDM.isAlgebraicStack.nonempty_smoothAtlas
  let I : Type u := A.U
  have hfsurj : Function.Surjective
      (fun s : A.U => dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map s) :=
    smoothAtlas_pointOfScheme_surjective X.X A
  -- Local finite-inertia chart at each atlas point.
  have hcov_ex : ∀ i : I,
      ∃ (W : StackInGroupoids.{u}) (V : Scheme.{u})
        (v : StackInGroupoids.Hom (schemeStack V) W)
        (f : StackInGroupoids.Hom W X.X),
        IsAlgebraicStack W ∧ IsAffine V ∧
        IsRepresentableWith
          (fun _ _ q => MorphismProperty.map
            ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
              MorphismProperty Scheme.{u}) yoneda q) v ∧
        IsRepresentableWith (HoldsViaSome @Etale) f ∧
        IsRepresentableWith IsSeparatedHom f ∧
        IsStabilizerPreserving f ∧
        dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map i ∈
          Set.range (Classical.choose (stackPoints_map_continuous f)) :=
    fun i => wellNighAffine_cover_of_finiteInertia X.X hDM.isAlgebraicStack hI
      (dmFiniteTypeProperStacks.pointOfScheme X.X A.U A.map i)
  choose W₀ V₀ v₀ f₀ hW₀ hAffV₀ hv₀ hfEt₀ hfSep₀ hStab₀ hcov₀ using hcov_ex
  let W : I → StackOver S := fun i => ⟨W₀ i, (f₀ i).vcomp X.toBase⟩
  let g : ∀ i, StackOver.Hom (W i) X := fun i => StackOver.Hom.mk' (f₀ i) fun T x =>
    congrArg (fun (η : StackInGroupoids.Hom (W i).X (schemeStack S)) =>
        pt (yoneda.obj S) ((η.app (.mk (op T))).toFunctor.obj x))
      (show (f₀ i).vcomp X.toBase = (W i).toBase from rfl)
  -- Expand the map-form hypothesis on `v₀ i` to the `yoneda.obj Z ≅ R.space` form.
  have hv_exp : ∀ (i : I) (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (W i).X),
      ∃ (R : SpaceRep (v₀ i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space)
        (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    intro i T t
    obtain ⟨R, X', Y', f', hf', ⟨φ⟩⟩ := (hv₀ i).2.2 T t
    obtain ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩ := hf'
    let hleft : yoneda.obj X' ≅ R.space :=
      ⟨φ.hom.left, φ.inv.left,
        congrArg Arrow.Hom.left φ.hom_inv_id, congrArg Arrow.Hom.left φ.inv_hom_id⟩
    let hright : yoneda.obj Y' ≅ yoneda.obj T :=
      ⟨φ.hom.right, φ.inv.right,
        congrArg Arrow.Hom.right φ.hom_inv_id, congrArg Arrow.Hom.right φ.inv_hom_id⟩
    let eT : Y' ≅ T := Yoneda.fullyFaithful.preimageIso hright
    have hmap : yoneda.map eT.hom = φ.hom.right := by
      show yoneda.map (Yoneda.fullyFaithful.preimageIso hright).hom = φ.hom.right
      simp only [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
      rfl
    refine ⟨R, X', hleft, f' ≫ eT.hom, ?_, ?_, ?_, ?_, ?_⟩
    · have hw := φ.hom.w
      simp only [Arrow.mk_hom] at hw
      have heq : hleft.hom ≫ R.toBase = yoneda.map (f' ≫ eT.hom) := by
        rw [Functor.map_comp, hmap, ← hw]
      exact heq
    · haveI : IsFinite f' := hFin
      exact inferInstanceAs (IsFinite (f' ≫ eT.hom))
    · haveI : Flat f' := hFlat
      exact inferInstanceAs (Flat (f' ≫ eT.hom))
    · haveI : LocallyOfFinitePresentation f' := hLfp
      exact inferInstanceAs (LocallyOfFinitePresentation (f' ≫ eT.hom))
    · haveI : Surjective f' := hSurj
      exact inferInstanceAs (Surjective (f' ≫ eT.hom))
  -- The affine categorical moduli scheme of each chart.
  have haff_ex : ∀ i : I,
      ∃ (U : Scheme.{u}) (w : StackInGroupoids.Hom (W i).X (schemeStack U))
        (q : V₀ i ⟶ U),
        IsAffine U ∧ IsIntegralHom q ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((v₀ i).vcomp w)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))) ∧
          (∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i).X (ofAlgSpace A)),
            ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
              Nonempty (Pseudofunctor.StrongTrans.Modification
                (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :=
    fun i => wellNighAffine_coarse_affine (W i).X (hW₀ i) (V₀ i) (hAffV₀ i) (v₀ i) (hv_exp i)
  choose Uc w q hAffU hqInt hmodq hInit using haff_ex
  -- The initial morphism `U i ⟶ S`, from initiality at `ofScheme.obj S`.
  let d₀ : ∀ i : I, AlgSpace.ofScheme.obj (Uc i) ⟶ AlgSpace.ofScheme.obj S :=
    fun i => Classical.choose
      ((hInit i (AlgSpace.ofScheme.obj S) (W i).toBase).exists)
  have huSmod : ∀ i : I, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (d₀ i).hom)) (W i).toBase) :=
    fun i => Classical.choose_spec
      ((hInit i (AlgSpace.ofScheme.obj S) (W i).toBase).exists)
  have hd₀ : ∀ i : I, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map
        (AlgSpace.ofScheme.preimage (d₀ i))))) (W i).toBase) := by
    intro i
    have h1 := CategoryTheory.Functor.map_preimage AlgSpace.ofScheme (d₀ i)
    have h2 : yoneda.map (AlgSpace.ofScheme.preimage (d₀ i)) = (d₀ i).hom := by
      have h3 := congrArg (fun m : AlgSpace.ofScheme.obj (Uc i) ⟶
          AlgSpace.ofScheme.obj S => m.hom) h1
      rwa [AlgSpace.ofScheme_map_hom] at h3
    rw [h2]
    exact huSmod i
  let uS : ∀ i : I, Uc i ⟶ S := fun i => AlgSpace.ofScheme.preimage (d₀ i)
  have hLocFT : ∀ i : I, LocallyOfFiniteType (uS i) :=
    fun i => wellNighAffine_coarse_locallyOfFiniteType hFT (W i) (hW₀ i) (g i) (hfEt₀ i)
      (V₀ i) (hAffV₀ i) (v₀ i) (hv_exp i) (Uc i) (w i) (hInit i) (uS i) (hd₀ i)
  -- Modifications into the discrete stack of a presheaf are equalities of strong transformations.
  have eq_of_mod : ∀ {F : SchPseudofunctor.{u}} {P : Scheme.{u}ᵒᵖ ⥤ Type u}
      {η θ : F.StrongTrans (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    intro F P η θ ⟨m⟩
    apply strongTrans_eq_of_pt
    intro T x
    exact hom_eq P ((m.app ⟨op T⟩).toNatTrans.app x)
  have mod_of_eq : ∀ {F : SchPseudofunctor.{u}} {G : SchPseudofunctor.{u}}
      {η θ : F.StrongTrans G}, η = θ →
        Nonempty (Pseudofunctor.StrongTrans.Modification η θ) := by
    intro F G η θ h
    subst h
    exact ⟨Pseudofunctor.StrongTrans.Modification.id η⟩
  have hWhow : ∀ i : I,
      (w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (uS i))) = (W i).toBase :=
    fun i => eq_of_mod (P := yoneda.obj S) (hd₀ i)
  let U' : I → Over S := fun i => Over.mk (uS i)
  -- The morphism `f i : W i ⟶ U i` of stacks over `S`.
  let f : ∀ i, StackOver.Hom (W i)
      (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj (U' i))) := fun i =>
    StackOver.Hom.mk' (w i) fun T x =>
      congrArg (fun (η : StackInGroupoids.Hom (W i).X (schemeStack S)) =>
          pt (yoneda.obj S) ((η.app (.mk (op T))).toFunctor.obj x))
        (hWhow i)
  have hWNA : ∀ i : I, IsRepresentableWith
      (fun F T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ F) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (v₀ i) := by
    intro i
    refine ⟨(hv₀ i).1, (hv₀ i).2.1, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, h1, h2, h3, h4, h5⟩ := hv_exp i T t
    exact ⟨R, Z, e, p, h1, h2, h3, h4, h5⟩
  have hAffU : ∀ i : I, IsAffine (U' i).left := fun i => hAffU i
  have hCov : ∀ x : dmFiniteTypeProperStacks.points X.X,
      ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (g i).left)) := by
    intro x
    obtain ⟨s, hs⟩ := hfsurj x
    exact ⟨s, hs ▸ hcov₀ s⟩
  have hInitial : ∀ (i : I) (A : AlgSpace.{u})
      (ψ : StackInGroupoids.Hom (W i).X (ofAlgSpace A)),
      ∃! φ : AlgSpace.ofScheme.obj (U' i).left ⟶ A,
        (f i).left.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) = ψ := by
    intro i A ψ
    obtain ⟨d, ⟨md⟩, hd⟩ := hInit i A ψ
    refine ⟨d, eq_of_mod (P := AlgSpace.toPresheaf.obj A) ⟨md⟩, fun φ' hφ' => hd φ' (mod_of_eq hφ')⟩
  refine ⟨A.U, W, g, U', hLocFT, V₀, v₀, hAffV₀, hWNA, hAffU, f,
    hW₀, fun i => hfEt₀ i, fun i => hfSep₀ i, fun i => hStab₀ i,
    hCov, hInitial⟩

end HodgeAtoms.Stack
