module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.descent_along_local_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.local_lift_of_scheme_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.reflects_iso_of_mono_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.arrow_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_data.groupoid_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_glue_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_glue_iso_stack_hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_invariant_glue
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
import StacksFrontier.AlgebraicGeometry.Groupoids.CechDescentInvariantOpen
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantAffineOpenQuasiFinite

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Stacks.Groupoids Stacks.Morphisms
open _root_.Stacks.AlgebraicGeometry.GroupoidScheme.InvariantCoverGlue
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Build the relation groupoid scheme `G` over `M` for `vP`, with its representation
property and the induced isomorphism on `vP`-images of the endpoints of any arrow of `G`. -/
private theorem pieceOpen_exists_relationGroupoid
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (hvP : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (pM : P ⟶ M)
    (hpMmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM)))) :
    ∃ (G : GroupoidScheme M) (eU : G.objects.left ≅ P),
      IsFiniteLocallyFree G.source.left ∧
      IsFiniteLocallyFree G.target.left ∧
      eU.hom ≫ pM = G.objects.hom ∧
      (∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
        Nonempty
          ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ G.arrows.left,
          w ≫ G.source.left = u₁ ≫ eU.inv ∧ w ≫ G.target.left = u₂ ≫ eU.inv) ∧
      (∀ (T : Scheme.{u}) (w : T ⟶ G.arrows.left),
        Nonempty
          ((((ofPresheafHom (yoneda.map (w ≫ G.source.left ≫ eU.hom))).vcomp vP).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((ofPresheafHom (yoneda.map (w ≫ G.target.left ≫ eU.hom))).vcomp vP).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) := by
  have hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Y'.toSchPseudofunctor) vP := by
    refine ⟨?_, ?_, ?_⟩
    · intro T; infer_instance
    · intro T; exact Y'.isGroupoid T
    · intro T t
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := hvP T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩
  obtain ⟨Z, s, t, Rrep, e, hs, ht, hsfin, hsflat, hslfp, htfin, htflat, htlfp⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_arrowScheme
      Y' P vP hpW'
  have hst : s ≫ pM = t ≫ pM := by
    obtain ⟨μ⟩ := hpMmod
    let x0 : Rrep.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
    let c0 := Rrep.objOf x0
    have hpt_s : Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.fst = s := by
      have h1 : (yoneda.map s).app (op Z) (𝟙 Z) = s := by simp
      simp only [hs, NatTrans.comp_app, ConcreteCategory.comp_apply, Rrep.toSource_app] at h1
      exact h1
    have hpt_t : Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.snd = t := by
      have h1 : (yoneda.map t).app (op Z) (𝟙 Z) = t := by simp
      simp only [ht, NatTrans.comp_app, ConcreteCategory.comp_apply, Rrep.toBase_app] at h1
      exact h1
    have hμs : pt (yoneda.obj M) (((vP.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.fst) =
        s ≫ pM := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        ((μ.app ⟨op Z⟩).toNatTrans.app c0.fst)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (op Z)
            (((ofPresheafHom (yoneda.map pM)).app ⟨op Z⟩).toFunctor.obj c0.fst) =
          (yoneda.map pM).app (op Z) (Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.fst) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map pM) c0.fst
      rw [hpt_s] at h2
      have h3 : (yoneda.map pM).app (op Z) s = s ≫ pM := by simp
      rw [h3] at h2
      rw [h2] at h
      exact h
    have hμt : pt (yoneda.obj M) (((vP.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.snd) =
        t ≫ pM := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        ((μ.app ⟨op Z⟩).toNatTrans.app c0.snd)
      have h2 : Pseudofunctor.ofPresheaf.objEquiv (op Z)
            (((ofPresheafHom (yoneda.map pM)).app ⟨op Z⟩).toFunctor.obj c0.snd) =
          (yoneda.map pM).app (op Z) (Pseudofunctor.ofPresheaf.objEquiv (op Z) c0.snd) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj (yoneda.map pM) c0.snd
      rw [hpt_t] at h2
      have h3 : (yoneda.map pM).app (op Z) t = t ≫ pM := by simp
      rw [h3] at h2
      rw [h2] at h
      exact h
    have hiso : pt (yoneda.obj M) (((vP.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.fst) =
        pt (yoneda.obj M) (((vP.vcomp c).app ⟨op Z⟩).toFunctor.obj c0.snd) :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj M)
        (((c.app ⟨op Z⟩).toFunctor.mapIso c0.iso).hom)
    rw [← hμs, hiso, hμt]
  obtain ⟨G, eU, eR, heU, -, hsrc, htgt, hrep⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openData_groupoidScheme
      Y' P vP Rrep Z e s t hs ht M pM hst
  have := hsfin
  have := hsflat
  have := hslfp
  have := htfin
  have := htflat
  have := htlfp
  have hflfs : IsFiniteLocallyFree G.source.left := by
    rw [Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    have h1 : eR.hom ≫ s ≫ eU.inv = G.source.left := by
      have h := congrArg (· ≫ eU.inv) hsrc
      simpa [Category.assoc] using h
    rw [← h1]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hflft : IsFiniteLocallyFree G.target.left := by
    rw [Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation]
    have h1 : eR.hom ≫ t ≫ eU.inv = G.target.left := by
      have h := congrArg (· ≫ eU.inv) htgt
      simpa [Category.assoc] using h
    rw [← h1]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  have hG_iso : ∀ (T : Scheme.{u}) (w : T ⟶ G.arrows.left),
      Nonempty
        ((((ofPresheafHom (yoneda.map (w ≫ G.source.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map (w ≫ G.target.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
    intro T w
    let c0 := Rrep.objOf (e.hom.app (op T) (w ≫ eR.hom))
    have hpt1 : pt (yoneda.obj P) c0.fst = w ≫ G.source.left ≫ eU.hom := by
      have h1 : Rrep.toSource.app (op T) (e.hom.app (op T) (w ≫ eR.hom)) =
          (yoneda.map s).app (op T) (w ≫ eR.hom) := by
        simp only [hs, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [Rrep.toSource_app] at h1
      have h2 : (yoneda.map s).app (op T) (w ≫ eR.hom) = (w ≫ eR.hom) ≫ s := rfl
      rw [h2, Category.assoc, hsrc] at h1
      exact h1
    have hpt2 : pt (yoneda.obj P) c0.snd = w ≫ G.target.left ≫ eU.hom := by
      have h1 : Rrep.toBase.app (op T) (e.hom.app (op T) (w ≫ eR.hom)) =
          (yoneda.map t).app (op T) (w ≫ eR.hom) := by
        simp only [ht, NatTrans.comp_app, ConcreteCategory.comp_apply]
      rw [Rrep.toBase_app] at h1
      have h2 : (yoneda.map t).app (op T) (w ≫ eR.hom) = (w ≫ eR.hom) ≫ t := rfl
      rw [h2, Category.assoc, htgt] at h1
      exact h1
    have heq1 : c0.fst =
        ((ofPresheafHom (yoneda.map (w ≫ G.source.left ≫ eU.hom))).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
      change pt (yoneda.obj P) c0.fst = 𝟙 T ≫ w ≫ G.source.left ≫ eU.hom
      rw [Category.id_comp]
      exact hpt1
    have heq2 : c0.snd =
        ((ofPresheafHom (yoneda.map (w ≫ G.target.left ≫ eU.hom))).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
      change pt (yoneda.obj P) c0.snd = 𝟙 T ≫ w ≫ G.target.left ≫ eU.hom
      rw [Category.id_comp]
      exact hpt2
    exact ⟨eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj heq1.symm) ≪≫
      c0.iso ≪≫ eqToIso (congrArg (vP.app ⟨op T⟩).toFunctor.obj heq2)⟩
  exact ⟨G, eU, hflfs, hflft, heU, hrep, hG_iso⟩

/-- Equality of two morphisms `wk ≫ f = wk ≫ g` in `hwk_init` when `wk ≫ f` and `wk ≫ g`
are both modification-related to `h'`. -/
private theorem pieceOpen_scheme_eq_of_init {O : StackInGroupoids.{u}} {Uk X : Scheme.{u}}
    {wk : StackInGroupoids.Hom O (schemeStack Uk)}
    (hwk_init : ∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h'))
    {f g : Uk ⟶ X} {h' : StackInGroupoids.Hom O (schemeStack X)}
    (hf : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (yoneda.map f))) h'))
    (hg : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (yoneda.map g))) h')) :
    f = g := by
  have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (AlgSpace.ofScheme.map f).hom)) h') := by
    rwa [AlgSpace.ofScheme_map_hom]
  have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (AlgSpace.ofScheme.map g).hom)) h') := by
    rwa [AlgSpace.ofScheme_map_hom]
  have huniq := hwk_init (AlgSpace.ofScheme.obj X) (ofAlgSpace_ofScheme_eq_schemeStack X ▸ h')
  have heq := huniq.unique h1 h2
  have h3 := congrArg (fun d => d.hom) heq
  rw [AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom] at h3
  have h4 := congrArg yoneda.preimage h3
  rw [Functor.preimage_map, Functor.preimage_map] at h4
  exact h4

/-- Composition modification: if `wk ≫ α ≅ h₀` and `h₀ ≫ β = h'`, then
`wk ≫ (α ≫ β) ≅ h'`. -/
private theorem pieceOpen_mod_comp {O : StackInGroupoids.{u}} {Uk X Y : Scheme.{u}}
    {wk : StackInGroupoids.Hom O (schemeStack Uk)}
    {h₀ : StackInGroupoids.Hom O (schemeStack X)}
    {h' : StackInGroupoids.Hom O (schemeStack Y)}
    {α : Uk ⟶ X} {β : X ⟶ Y}
    (h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (yoneda.map α))) h₀))
    (h2 : h₀.vcomp (ofPresheafHom (yoneda.map β)) = h') :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (yoneda.map (α ≫ β)))) h') := by
  obtain ⟨m1⟩ := h1
  rw [yoneda.map_comp]
  exact ⟨((Pseudofunctor.StrongTrans.whiskerLeft wk
    (Pseudofunctor.ofPresheafMapComp (yoneda.map α) (yoneda.map β)).hom).as.vcomp
    (Pseudofunctor.StrongTrans.associator wk (ofPresheafHom (yoneda.map α))
      (ofPresheafHom (yoneda.map β))).inv.as).vcomp
    ((Pseudofunctor.StrongTrans.whiskerRight ⟨m1⟩ _).as.vcomp
      (nonempty_modification_of_eq h2).some)⟩

/-- If two `A`-points over `T` have isomorphic images in `O` under `a`, then their images
under `q₀ = eA.hom ≫ pieceQuot i₀` are equal. -/
private theorem pieceOpen_q0_eq_of_a_iso
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (A : Scheme.{u}) (ι : A ⟶ P)
    (O : StackInGroupoids.{u}) (o : StackInGroupoids.Hom O Y')
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) a
      (ofPresheafHom (yoneda.map ι)) o vP)
    (G : GroupoidScheme M) (eU : G.objects.left ≅ P)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ∃ w : T ⟶ G.arrows.left,
        w ≫ G.source.left = u₁ ≫ eU.inv ∧ w ≫ G.target.left = u₂ ≫ eU.inv)
    {I : Type u} (i₀ : I) (Q : I → G.objects.left.Opens)
    (hQinv : ∀ i, IsInvariantOpen G (Q i))
    (eA : A ≅ (piece G Q hQinv i₀).objects.left)
    (heA_incl : eA.hom ≫ pieceIncl G Q hQinv i₀ = ι ≫ eU.inv)
    {T : Scheme.{u}} {a₁ b₁ : (schemeStack A).toSchPseudofunctor.obj (.mk (op T))}
    (eiso : (a.app (.mk (op T))).toFunctor.obj a₁ ≅
      (a.app (.mk (op T))).toFunctor.obj b₁) :
    pt (yoneda.obj A) a₁ ≫ (eA.hom ≫ pieceQuot G Q hQinv i₀) =
      pt (yoneda.obj A) b₁ ≫ (eA.hom ≫ pieceQuot G Q hQinv i₀) := by
  have h1 : (((ofPresheafHom (yoneda.map (pt (yoneda.obj A) a₁ ≫ ι))).vcomp vP).app
      ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj a₁ := by
    refine congrArg (vP.app ⟨op T⟩).toFunctor.obj ?_
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
    change (𝟙 T ≫ pt (yoneda.obj A) a₁ ≫ ι) = pt (yoneda.obj A) a₁ ≫ ι
    exact Category.id_comp _
  have h2 : (((ofPresheafHom (yoneda.map (pt (yoneda.obj A) b₁ ≫ ι))).vcomp vP).app
      ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj b₁ := by
    refine congrArg (vP.app ⟨op T⟩).toFunctor.obj ?_
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
    change (𝟙 T ≫ pt (yoneda.obj A) b₁ ≫ ι) = pt (yoneda.obj A) b₁ ≫ ι
    exact Category.id_comp _
  have hnonempty_vP : Nonempty
      ((((ofPresheafHom (yoneda.map (pt (yoneda.obj A) a₁ ≫ ι))).vcomp vP).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((ofPresheafHom (yoneda.map (pt (yoneda.obj A) b₁ ≫ ι))).vcomp vP).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
    obtain ⟨μ⟩ := hcart.twoCell
    let μa : ((a.vcomp o).app ⟨op T⟩).toFunctor.obj a₁ ≅
        (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj a₁ :=
      ⟨(μ.hom.as.app ⟨op T⟩).toNatTrans.app a₁,
       (μ.inv.as.app ⟨op T⟩).toNatTrans.app a₁,
       congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app a₁) μ.hom_inv_id,
       congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app a₁) μ.inv_hom_id⟩
    let μb : ((a.vcomp o).app ⟨op T⟩).toFunctor.obj b₁ ≅
        (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj b₁ :=
      ⟨(μ.hom.as.app ⟨op T⟩).toNatTrans.app b₁,
       (μ.inv.as.app ⟨op T⟩).toNatTrans.app b₁,
       congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app b₁) μ.hom_inv_id,
       congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app b₁) μ.inv_hom_id⟩
    exact ⟨eqToIso h1 ≪≫ μa.symm ≪≫ (o.app ⟨op T⟩).toFunctor.mapIso eiso ≪≫ μb ≪≫ eqToIso h2.symm⟩
  obtain ⟨w, hws, hwt⟩ := hrep T (pt (yoneda.obj A) a₁ ≫ ι) (pt (yoneda.obj A) b₁ ≫ ι) hnonempty_vP
  have hpbSrc := Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_restrictInvariantOpenHom_source
    G (Q i₀) (hQinv i₀)
  have hcond : w ≫ G.source.left =
      (pt (yoneda.obj A) a₁ ≫ eA.hom) ≫
        (restrictInvariantOpenHom G (Q i₀) (hQinv i₀)).mapObjects.left := by
    rw [hws, Category.assoc]
    exact (congrArg (pt (yoneda.obj A) a₁ ≫ ·) heA_incl).symm
  let wp : T ⟶ (piece G Q hQinv i₀).arrows.left :=
    hpbSrc.lift w (pt (yoneda.obj A) a₁ ≫ eA.hom) hcond
  have hwp_s : wp ≫ (piece G Q hQinv i₀).source.left = pt (yoneda.obj A) a₁ ≫ eA.hom :=
    hpbSrc.lift_snd _ _ _
  have hwp_t : wp ≫ (piece G Q hQinv i₀).target.left = pt (yoneda.obj A) b₁ ≫ eA.hom := by
    refine (cancel_mono (pieceIncl G Q hQinv i₀)).1 ?_
    rw [Category.assoc, ← (restrictInvariantOpenHom G (Q i₀) (hQinv i₀)).map_target_left,
      ← Category.assoc, hpbSrc.lift_fst, hwt, Category.assoc,
      ← heA_incl, Category.assoc]
  calc pt (yoneda.obj A) a₁ ≫ (eA.hom ≫ pieceQuot G Q hQinv i₀)
      = (pt (yoneda.obj A) a₁ ≫ eA.hom) ≫ pieceQuot G Q hQinv i₀ := by
        simp only [Category.assoc]
    _ = (wp ≫ (piece G Q hQinv i₀).source.left) ≫ pieceQuot G Q hQinv i₀ := by
        rw [hwp_s]
    _ = wp ≫ (piece G Q hQinv i₀).target.left ≫ pieceQuot G Q hQinv i₀ := by
        rw [Category.assoc,
          Stacks.AlgebraicGeometry.GroupoidScheme.target_comp_objectsToInvariantSpectrum]
    _ = (pt (yoneda.obj A) b₁ ≫ eA.hom) ≫ pieceQuot G Q hQinv i₀ := by
        rw [← Category.assoc, hwp_t]
    _ = pt (yoneda.obj A) b₁ ≫ (eA.hom ≫ pieceQuot G Q hQinv i₀) := by
        simp only [Category.assoc]

/-- Descent of a morphism `q₀ : A ⟶ S` invariant on `a`-isomorphic points along `a` to
`h₀ : O ⟶ h_S` and the induced map `α : Uk ⟶ S` with `wk ≫ α ≅ h₀` and `qk ≫ α = q₀`. -/
private theorem pieceOpen_descent
    {A : Scheme.{u}} {O : StackInGroupoids.{u}}
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    {Uk : Scheme.{u}} (wk : StackInGroupoids.Hom O (schemeStack Uk))
    (hwk_init : ∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h'))
    {qk : A ⟶ Uk}
    (hqmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))))
    {S : Scheme.{u}} (q₀ : A ⟶ S)
    (hq₀_eq : ∀ {T : Scheme.{u}} {a₁ b₁ : (schemeStack A).toSchPseudofunctor.obj (.mk (op T))},
      ((a.app (.mk (op T))).toFunctor.obj a₁ ≅ (a.app (.mk (op T))).toFunctor.obj b₁) →
      pt (yoneda.obj A) a₁ ≫ q₀ = pt (yoneda.obj A) b₁ ≫ q₀) :
    ∃ (h₀ : StackInGroupoids.Hom O (schemeStack S))
      (α : Uk ⟶ S),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (a.vcomp h₀) (ofPresheafHom (yoneda.map q₀))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (wk.vcomp (ofPresheafHom (yoneda.map α))) h₀) ∧
      qk ≫ α = q₀ := by
  have hsubP : ∀ {T : Scheme.{u}}
      {x y : (schemeStack S).toSchPseudofunctor.obj (.mk (op T))}
      (f g : x ⟶ y), f = g := by
    intro T x y f g
    have h : ∀ a₁ c₁ : (x.down ⟶ y.down), a₁ = c₁ := fun a₁ c₁ => by cases a₁; cases c₁; rfl
    exact h f g
  let ψ0 : StackInGroupoids.Hom (schemeStack A) (schemeStack S) :=
    ofPresheafHom (yoneda.map q₀)
  obtain ⟨h₀, η₀, -, -⟩ := descentAlongLocalLifts a ψ0
    (fun {T} w => by
      obtain ⟨V', e', s', ⟨_, hflat, hlfp, hsurj⟩, hiso⟩ :=
        exists_local_lift_of_scheme_rep a
          (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
          (ha T) w
      exact ⟨V', e', s', hflat, hlfp, hsurj, hiso⟩)
    (fun {T a₁ b₁} eiso => Pseudofunctor.ofPresheaf.isoMk (X := op T) (hq₀_eq eiso))
    (by intro T' T f a₁ b₁ eiso; exact hsubP _ _)
    (by intro T a₁ b₁ c₁ e₁ e₂; apply Iso.ext; exact hsubP _ _)
  obtain ⟨dα, hdα, -⟩ := hwk_init (AlgSpace.ofScheme.obj S)
    (ofAlgSpace_ofScheme_eq_schemeStack S ▸ h₀)
  let α : Uk ⟶ S := yoneda.preimage dα.hom
  have hαmap : yoneda.map α = dα.hom := yoneda.map_preimage dα.hom
  have hmod_wkα : Nonempty (Pseudofunctor.StrongTrans.Modification
      (wk.vcomp (ofPresheafHom (yoneda.map α))) h₀) := by
    have h := hdα; rw [← hαmap] at h; exact h
  have hqkα : qk ≫ α = q₀ := by
    obtain ⟨m1⟩ := hmod_wkα
    have hmod_a : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom (yoneda.map qk)).vcomp (ofPresheafHom (yoneda.map α))) ψ0) := by
      refine modification_pointwise_iff.mpr (fun T x => ?_)
      have h1 := modification_pointwise_iff.mp hqmod T x
      have h2 := modification_pointwise_iff.mp ⟨m1⟩ T ((a.app ⟨op T⟩).toFunctor.obj x)
      have h3 := modification_pointwise_iff.mp ⟨η₀⟩ T x
      calc pt (yoneda.obj S)
            ((((ofPresheafHom (yoneda.map qk)).vcomp
              (ofPresheafHom (yoneda.map α))).app ⟨op T⟩).toFunctor.obj x)
          = pt (yoneda.obj Uk)
              (((ofPresheafHom (yoneda.map qk)).app ⟨op T⟩).toFunctor.obj x) ≫ α := rfl
        _ = pt (yoneda.obj Uk)
              (((a.vcomp wk).app ⟨op T⟩).toFunctor.obj x) ≫ α :=
            congrArg (· ≫ α) h1.symm
        _ = pt (yoneda.obj S)
              (((wk.vcomp (ofPresheafHom (yoneda.map α))).app ⟨op T⟩).toFunctor.obj
                ((a.app ⟨op T⟩).toFunctor.obj x)) := rfl
        _ = pt (yoneda.obj S)
              ((h₀.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj x)) := h2
        _ = pt (yoneda.obj S)
              ((ψ0.app ⟨op T⟩).toFunctor.obj x) := h3
    obtain ⟨mod_a⟩ := hmod_a
    have mod4 : Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.ofPresheafMap (yoneda.map qk ≫ yoneda.map α))
        (Pseudofunctor.ofPresheafMap (yoneda.map q₀)) :=
      (Pseudofunctor.ofPresheafMapComp _ _).hom.as.vcomp mod_a
    have hα' := Pseudofunctor.eq_of_ofPresheafMap_modification mod4
    have h2 := congrArg (fun f => f.app (op A) (𝟙 A)) hα'
    simpa using h2
  exact ⟨h₀, α, ⟨η₀⟩, hmod_wkα, hqkα⟩

/-- Invariance of `eA.inv ≫ qk` under the restricted groupoid piece, using `ho` (open
immersion = monomorphism) and the 2-cartesian square `hcart`. -/
private theorem pieceOpen_qk_inv
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (A : Scheme.{u}) (ι : A ⟶ P)
    (O : StackInGroupoids.{u}) (o : StackInGroupoids.Hom O Y')
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) a
      (ofPresheafHom (yoneda.map ι)) o vP)
    (ho : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (Uk : Scheme.{u}) (wk : StackInGroupoids.Hom O (schemeStack Uk))
    (qk : A ⟶ Uk)
    (hqmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))))
    (G : GroupoidScheme M) (eU : G.objects.left ≅ P)
    (hG_iso : ∀ (T : Scheme.{u}) (w : T ⟶ G.arrows.left),
      Nonempty
        ((((ofPresheafHom (yoneda.map (w ≫ G.source.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map (w ≫ G.target.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))
    {I : Type u} (i₀ : I) (Q : I → G.objects.left.Opens)
    (hQinv : ∀ i, IsInvariantOpen G (Q i))
    (eA : A ≅ (piece G Q hQinv i₀).objects.left)
    (heA_P : eA.hom ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom = ι) :
    (piece G Q hQinv i₀).target.left ≫ (eA.inv ≫ qk) =
      (piece G Q hQinv i₀).source.left ≫ (eA.inv ≫ qk) := by
  let T := (piece G Q hQinv i₀).arrows.left
  let wG : T ⟶ G.arrows.left := (restrictInvariantOpenHom G (Q i₀) (hQinv i₀)).mapArrows.left
  let sA : T ⟶ A := (piece G Q hQinv i₀).source.left ≫ eA.inv
  let tA : T ⟶ A := (piece G Q hQinv i₀).target.left ≫ eA.inv
  have hsAP : sA ≫ ι = wG ≫ G.source.left ≫ eU.hom := by
    calc sA ≫ ι = (piece G Q hQinv i₀).source.left ≫ eA.inv ≫
            (eA.hom ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom) := by
          simp only [sA, heA_P, Category.assoc]
      _ = (piece G Q hQinv i₀).source.left ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom := by
          simp only [← Category.assoc eA.inv eA.hom, Iso.inv_hom_id, Category.id_comp]
      _ = wG ≫ G.source.left ≫ eU.hom := by
          rw [← Category.assoc, ← (restrictInvariantOpenHom G (Q i₀) (hQinv i₀)).map_source_left,
            Category.assoc]
  have htAP : tA ≫ ι = wG ≫ G.target.left ≫ eU.hom := by
    calc tA ≫ ι = (piece G Q hQinv i₀).target.left ≫ eA.inv ≫
            (eA.hom ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom) := by
          simp only [tA, heA_P, Category.assoc]
      _ = (piece G Q hQinv i₀).target.left ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom := by
          simp only [← Category.assoc eA.inv eA.hom, Iso.inv_hom_id, Category.id_comp]
      _ = wG ≫ G.target.left ≫ eU.hom := by
          rw [← Category.assoc, ← (restrictInvariantOpenHom G (Q i₀) (hQinv i₀)).map_target_left,
            Category.assoc]
  obtain ⟨γvP⟩ := hG_iso T wG
  obtain ⟨μ⟩ := hcart.twoCell
  have hs_eq : (((ofPresheafHom (yoneda.map (wG ≫ G.source.left ≫ eU.hom))).vcomp vP).app
      ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩ := by
    refine congrArg (vP.app ⟨op T⟩).toFunctor.obj ?_
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
    change 𝟙 T ≫ wG ≫ G.source.left ≫ eU.hom = sA ≫ ι
    rw [Category.id_comp, hsAP]
  have ht_eq : (((ofPresheafHom (yoneda.map (wG ≫ G.target.left ≫ eU.hom))).vcomp vP).app
      ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩ := by
    refine congrArg (vP.app ⟨op T⟩).toFunctor.obj ?_
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj P) (op T)).injective
    change 𝟙 T ≫ wG ≫ G.target.left ≫ eU.hom = tA ≫ ι
    rw [Category.id_comp, htAP]
  let μs : (o.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩) ≅
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩ :=
    ⟨(μ.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨sA⟩⟩,
     (μ.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨sA⟩⟩,
     congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨sA⟩⟩) μ.hom_inv_id,
     congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨sA⟩⟩) μ.inv_hom_id⟩
  let μt : (o.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩) ≅
      (((ofPresheafHom (yoneda.map ι)).vcomp vP).app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩ :=
    ⟨(μ.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨tA⟩⟩,
     (μ.inv.as.app ⟨op T⟩).toNatTrans.app ⟨⟨tA⟩⟩,
     congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨tA⟩⟩) μ.hom_inv_id,
     congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ⟨⟨tA⟩⟩) μ.inv_hom_id⟩
  let γo : (o.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩) ≅
      (o.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩) :=
    μs ≪≫ eqToIso hs_eq.symm ≪≫ γvP ≪≫ eqToIso ht_eq ≪≫ μt.symm
  obtain ⟨γa⟩ := reflectsIso_of_mono_rep o (fun t => by
    obtain ⟨R, Z, e, p, hp, hpopen⟩ := ho T t
    haveI : IsOpenImmersion p := hpopen
    haveI : ∀ S, Mono ((yoneda.map p).app S) := fun _ =>
      (mono_iff_injective _).2 fun _ _ h => (cancel_mono p).1 h
    haveI : Mono (yoneda.map p) := NatTrans.mono_of_mono_app _
    refine ⟨R, ?_⟩
    rw [(Iso.eq_inv_comp e).2 hp]
    exact mono_comp _ _) _ _ ⟨γo⟩
  have hwk_eq := hom_eq (yoneda.obj Uk) ((wk.app ⟨op T⟩).toFunctor.map γa.hom)
  have h1 := modification_pointwise_iff.mp hqmod T ⟨⟨sA⟩⟩
  have h2 := modification_pointwise_iff.mp hqmod T ⟨⟨tA⟩⟩
  change tA ≫ qk = sA ≫ qk
  calc tA ≫ qk = pt (yoneda.obj Uk)
          (((ofPresheafHom (yoneda.map qk)).app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩) := rfl
    _ = pt (yoneda.obj Uk) (((a.vcomp wk).app ⟨op T⟩).toFunctor.obj ⟨⟨tA⟩⟩) := h2.symm
    _ = pt (yoneda.obj Uk) (((a.vcomp wk).app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩) := hwk_eq.symm
    _ = pt (yoneda.obj Uk)
          (((ofPresheafHom (yoneda.map qk)).app ⟨op T⟩).toFunctor.obj ⟨⟨sA⟩⟩) := h1
    _ = sA ≫ qk := rfl

/-- Compare `Uk` with the invariant spectrum of one saturated piece `Q₀` of the relation
groupoid `G` and identify `ek` with an isomorphism followed by the open immersion into `M`. -/
private theorem pieceOpen_compare_iso
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (A : Scheme.{u}) (ι : A ⟶ P)
    (O : StackInGroupoids.{u}) (o : StackInGroupoids.Hom O Y')
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) a
      (ofPresheafHom (yoneda.map ι)) o vP)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (ho : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (Uk : Scheme.{u}) (wk : StackInGroupoids.Hom O (schemeStack Uk))
    (hwk_init : ∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h'))
    (qk : A ⟶ Uk)
    (hqmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))))
    (ek : Uk ⟶ M) (pM : P ⟶ M)
    (hpMmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM))))
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      (o.vcomp c) (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))))
    (G : GroupoidScheme M) [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (eU : G.objects.left ≅ P)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ∃ w : T ⟶ G.arrows.left,
        w ≫ G.source.left = u₁ ≫ eU.inv ∧ w ≫ G.target.left = u₂ ≫ eU.inv)
    (hG_iso : ∀ (T : Scheme.{u}) (w : T ⟶ G.arrows.left),
      Nonempty
        ((((ofPresheafHom (yoneda.map (w ≫ G.source.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map (w ≫ G.target.left ≫ eU.hom))).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))))
    {I : Type u} (i₀ : I) (Q : I → G.objects.left.Opens)
    (hQinv : ∀ i, IsInvariantOpen G (Q i)) (hQaff : ∀ i, IsAffineOpen (Q i))
    (eA : A ≅ (piece G Q hQinv i₀).objects.left)
    (heA_incl : eA.hom ≫ pieceIncl G Q hQinv i₀ = ι ≫ eU.inv)
    (N : Scheme.{u}) (q : G.objects.left ⟶ N)
    (ιN : ∀ i, pieceSpec G Q hQinv i ⟶ N)
    (hιNopen : ∀ i, IsOpenImmersion (ιN i))
    (hιNrestrict : ∀ i, pieceIncl G Q hQinv i ≫ q = pieceQuot G Q hQinv i ≫ ιN i)
    (ψ : N ≅ M) (hψ : eU.inv ≫ q ≫ ψ.hom = pM) :
    IsOpenImmersion ek := by
  have heA_P : eA.hom ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom = ι := by
    rw [← Category.assoc, heA_incl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let q₀ : A ⟶ pieceSpec G Q hQinv i₀ := eA.hom ≫ pieceQuot G Q hQinv i₀
  obtain ⟨h₀, α, hη₀, hmod_wkα, hqkα⟩ :=
    pieceOpen_descent a ha wk hwk_init hqmod q₀
      (fun eiso => pieceOpen_q0_eq_of_a_iso Y' M P vP A ι O o a hcart G eU hrep
        i₀ Q hQinv eA heA_incl eiso)
  have hqkinv := pieceOpen_qk_inv Y' M P vP A ι O o a hcart ho Uk wk qk hqmod G eU hG_iso
    i₀ Q hQinv eA heA_P
  have := piece_isAffine_objects G Q hQinv hQaff i₀
  have := piece_isAffine_arrows G Q hQinv hQaff i₀
  have := piece_flf_source G Q hQinv i₀
  have := piece_flf_target G Q hQinv i₀
  obtain ⟨β, hβ, -⟩ :=
    Stacks.AlgebraicGeometry.GroupoidScheme.existsUnique_comp_objectsToInvariantSpectrum_scheme
      (piece G Q hQinv i₀) (eA.inv ≫ qk) hqkinv
  have hq0β : q₀ ≫ β = qk := by
    calc q₀ ≫ β = eA.hom ≫ pieceQuot G Q hQinv i₀ ≫ β := Category.assoc _ _ _
      _ = eA.hom ≫ eA.inv ≫ qk := by rw [hβ]
      _ = qk := by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hβα : β ≫ α = 𝟙 (pieceSpec G Q hQinv i₀) := by
    refine (Stacks.AlgebraicGeometry.GroupoidScheme.existsUnique_comp_objectsToInvariantSpectrum_scheme
      (piece G Q hQinv i₀) (pieceQuot G Q hQinv i₀)
      (Stacks.AlgebraicGeometry.GroupoidScheme.target_comp_objectsToInvariantSpectrum _)).unique
      ?_ (Category.comp_id _)
    calc pieceQuot G Q hQinv i₀ ≫ (β ≫ α)
        = (eA.inv ≫ qk) ≫ α := by rw [← Category.assoc, hβ]
      _ = eA.inv ≫ q₀ := by rw [Category.assoc, hqkα]
      _ = pieceQuot G Q hQinv i₀ := by
          simp only [q₀, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hlift : ∀ {T : Scheme.{u}} (w : O.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (V' : Scheme.{u}) (e' : V' ⟶ T) (s' : V' ⟶ A),
        Flat e' ∧ LocallyOfFinitePresentation e' ∧ Surjective e' ∧
        Nonempty ((a.app (.mk (op V'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V' ⟶ A)) from ⟨⟨s'⟩⟩) ≅
          (O.toSchPseudofunctor.map e'.op.toLoc).toFunctor.obj w) := fun {T} w => by
    obtain ⟨V', e', s', ⟨_, hflat, hlfp, hsurj⟩, hiso⟩ :=
      exists_local_lift_of_scheme_rep a
        (Q := fun _ _ p => IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
        (ha T) w
    exact ⟨V', e', s', hflat, hlfp, hsurj, hiso⟩
  have hh0β : h₀.vcomp (ofPresheafHom (yoneda.map β)) = wk := by
    apply schemeStackHom_eq_of_localLifts hlift
    refine modification_pointwise_iff.mpr (fun T x => ?_)
    have h1 := modification_pointwise_iff.mp hη₀ T x
    have h2 := modification_pointwise_iff.mp hqmod T x
    calc pt (yoneda.obj Uk)
          (((a.vcomp (h₀.vcomp (ofPresheafHom (yoneda.map β)))).app ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj (pieceSpec G Q hQinv i₀))
            ((h₀.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj x)) ≫ β := rfl
      _ = pt (yoneda.obj (pieceSpec G Q hQinv i₀))
            (((ofPresheafHom (yoneda.map q₀)).app ⟨op T⟩).toFunctor.obj x) ≫ β :=
          congrArg (· ≫ β) h1
      _ = pt (yoneda.obj A) x ≫ q₀ ≫ β := rfl
      _ = pt (yoneda.obj A) x ≫ qk := by rw [hq0β]
      _ = pt (yoneda.obj Uk)
            (((ofPresheafHom (yoneda.map qk)).app ⟨op T⟩).toFunctor.obj x) := rfl
      _ = pt (yoneda.obj Uk) (((a.vcomp wk).app ⟨op T⟩).toFunctor.obj x) := h2.symm
  have hαβ : α ≫ β = 𝟙 Uk :=
    pieceOpen_scheme_eq_of_init hwk_init
      (pieceOpen_mod_comp hmod_wkα hh0β)
      ⟨(Pseudofunctor.StrongTrans.whiskerLeft wk
        (Pseudofunctor.ofPresheafMapId (yoneda.obj Uk)).hom).as.vcomp
        (Pseudofunctor.StrongTrans.rightUnitor wk).hom.as⟩
  have : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
  have hq0_M : q₀ ≫ ιN i₀ ≫ ψ.hom = ι ≫ pM := by
    calc q₀ ≫ ιN i₀ ≫ ψ.hom
        = eA.hom ≫ (pieceQuot G Q hQinv i₀ ≫ ιN i₀) ≫ ψ.hom := by
          simp only [q₀, Category.assoc]
      _ = eA.hom ≫ (pieceIncl G Q hQinv i₀ ≫ q) ≫ ψ.hom := by
          rw [← hιNrestrict i₀]
      _ = (eA.hom ≫ pieceIncl G Q hQinv i₀ ≫ eU.hom) ≫ (eU.inv ≫ q ≫ ψ.hom) := by
          simp only [Category.assoc, ← Category.assoc eU.hom eU.inv, Iso.hom_inv_id,
            Category.id_comp]
      _ = ι ≫ pM := by rw [heA_P, hψ]
  have hh0_M : h₀.vcomp (ofPresheafHom (yoneda.map (ιN i₀ ≫ ψ.hom))) = o.vcomp c := by
    apply schemeStackHom_eq_of_localLifts hlift
    refine modification_pointwise_iff.mpr (fun T x => ?_)
    obtain ⟨ec⟩ := hcart.twoCell
    have h1 := modification_pointwise_iff.mp hη₀ T x
    have hφ := hom_eq (yoneda.obj M)
      ((c.app ⟨op T⟩).toFunctor.map ((ec.hom.as.app ⟨op T⟩).toNatTrans.app x))
    have h4 := modification_pointwise_iff.mp hpMmod T
      (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)
    calc pt (yoneda.obj M)
          (((a.vcomp (h₀.vcomp (ofPresheafHom (yoneda.map (ιN i₀ ≫ ψ.hom))))).app
            ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj (pieceSpec G Q hQinv i₀))
            ((h₀.app ⟨op T⟩).toFunctor.obj ((a.app ⟨op T⟩).toFunctor.obj x)) ≫
            (ιN i₀ ≫ ψ.hom) := rfl
      _ = pt (yoneda.obj (pieceSpec G Q hQinv i₀))
            (((ofPresheafHom (yoneda.map q₀)).app ⟨op T⟩).toFunctor.obj x) ≫
            (ιN i₀ ≫ ψ.hom) := congrArg (· ≫ (ιN i₀ ≫ ψ.hom)) h1
      _ = pt (yoneda.obj A) x ≫ q₀ ≫ ιN i₀ ≫ ψ.hom := rfl
      _ = pt (yoneda.obj A) x ≫ ι ≫ pM := by rw [hq0_M]
      _ = pt (yoneda.obj M)
            (((ofPresheafHom (yoneda.map pM)).app ⟨op T⟩).toFunctor.obj
              (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)) := rfl
      _ = pt (yoneda.obj M)
            (((vP.vcomp c).app ⟨op T⟩).toFunctor.obj
              (((ofPresheafHom (yoneda.map ι)).app ⟨op T⟩).toFunctor.obj x)) := h4.symm
      _ = pt (yoneda.obj M)
            (((o.vcomp c).app ⟨op T⟩).toFunctor.obj
              ((a.app ⟨op T⟩).toFunctor.obj x)) := hφ.symm
  have hek_eq : α ≫ ιN i₀ ≫ ψ.hom = ek :=
    pieceOpen_scheme_eq_of_init hwk_init
      (pieceOpen_mod_comp hmod_wkα hh0_M)
      (nonempty_modification_symm_stack (G := schemeStack M) hcompat)
  have : IsOpenImmersion (ιN i₀) := hιNopen i₀
  rw [← hek_eq]
  infer_instance

/-- The comparison map `ek : Uk → M` for one saturated piece (built in
`coarseInduced_etale_of_wellNighAffineTarget_pieceCoarse`) is an open immersion:
locality of the coarse scheme for the open substack `O` of `Y'`, under the separated
étale reduction `gP : P → V` with `V` affine and saturation of the affine open `A`
(as in Stacks Tag 0DUS / 0DUR). Without those hypotheses the claim is false
(proposal verdict 275258). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_pieces_piece_open"]
theorem coarseInduced_etale_of_wellNighAffineTarget_pieceOpen
    (Y' : StackInGroupoids.{u}) (M : Scheme.{u})
    (c : StackInGroupoids.Hom Y' (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom Y' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : Scheme.{u}) (vP : StackInGroupoids.Hom (schemeStack P) Y')
    (hvP : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep vP t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (V : Scheme.{u}) (hV : IsAffine V) (gP : P ⟶ V)
    (hgPet : Etale gP) (hgPsep : IsSeparated gP)
    (A : Scheme.{u}) (hA : IsAffine A) (ι : A ⟶ P) (hιopen : IsOpenImmersion ι)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp vP).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A, w ≫ ι = u₁) ↔ ∃ w : T ⟶ A, w ≫ ι = u₂))
    (O : StackInGroupoids.{u}) (o : StackInGroupoids.Hom O Y')
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) a
      (ofPresheafHom (yoneda.map ι)) o vP)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (ho : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y'),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (Uk : Scheme.{u}) (hUk : IsAffine Uk)
    (wk : StackInGroupoids.Hom O (schemeStack Uk))
    (hwk_init : ∀ (A' : AlgSpace.{u}) (h' : StackInGroupoids.Hom O (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj Uk ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h'))
    (qk : A ⟶ Uk) (hqint : IsIntegralHom qk) (hqsurj : Surjective qk)
    (hqmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))))
    (ek : Uk ⟶ M) (pM : P ⟶ M)
    (hpMmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vP.vcomp c) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pM))))
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      (o.vcomp c) (wk.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek)))))
    (hqeq : qk ≫ ek = ι ≫ pM) :
    IsOpenImmersion ek := by
  classical
  -- Step 1: Relation groupoid scheme `G` over `M` for `vP`.
  obtain ⟨G, eU, hflfs, hflft, heU, hrep, hG_iso⟩ :=
    pieceOpen_exists_relationGroupoid Y' M c P vP hvP pM hpMmod
  have := hflfs
  have := hflft
  -- Step 2: The affine open `Q₀ ⊆ G.objects.left` corresponding to `A` is invariant by `hsat`.
  have : IsAffine A := hA
  have : IsOpenImmersion ι := hιopen
  let Q₀ : G.objects.left.Opens := (ι ≫ eU.inv).opensRange
  have hQ₀aff : IsAffineOpen Q₀ := isAffineOpen_opensRange (ι ≫ eU.inv)
  have hQ₀inv : IsInvariantOpen G Q₀ := by
    rw [Stacks.Groupoids.isInvariantOpen_iff_preimage_eq]
    apply le_antisymm
    · let T := (G.source.left ⁻¹ᵁ Q₀).toScheme
      let j : T ⟶ G.arrows.left := (G.source.left ⁻¹ᵁ Q₀).ι
      have hfac1 : ∃ w : T ⟶ A, w ≫ ι = j ≫ G.source.left ≫ eU.hom := by
        have hr : Set.range (j ≫ G.source.left ≫ eU.hom) ⊆ Set.range ι := by
          rintro _ ⟨x, rfl⟩
          have hx : G.source.left (j x) ∈ Q₀ := x.2
          obtain ⟨a₀, ha₀⟩ := hx
          refine ⟨a₀, ?_⟩
          have h := congrArg eU.hom ha₀
          simp only [Scheme.Hom.comp_apply] at h ⊢
          have hc := congrArg (fun f : P ⟶ P => f.base (ι a₀)) eU.inv_hom_id
          change eU.hom.base (eU.inv.base (ι a₀)) = ι a₀ at hc
          exact hc.symm.trans h
        exact ⟨IsOpenImmersion.lift ι (j ≫ G.source.left ≫ eU.hom) hr,
          IsOpenImmersion.lift_fac _ _ _⟩
      obtain ⟨w2, hw2⟩ := (hsat T (j ≫ G.source.left ≫ eU.hom)
        (j ≫ G.target.left ≫ eU.hom) (hG_iso T j)).mp hfac1
      intro r hr
      have hmem : (j ≫ G.target.left) ⟨r, hr⟩ ∈ Q₀ := by
        have hcomp : j ≫ G.target.left = w2 ≫ (ι ≫ eU.inv) := by
          have h := congrArg (· ≫ eU.inv) hw2
          simpa [Category.assoc] using h.symm
        rw [hcomp]
        exact ⟨w2 ⟨r, hr⟩, rfl⟩
      exact hmem
    · let T := (G.target.left ⁻¹ᵁ Q₀).toScheme
      let j : T ⟶ G.arrows.left := (G.target.left ⁻¹ᵁ Q₀).ι
      have hfac2 : ∃ w : T ⟶ A, w ≫ ι = j ≫ G.target.left ≫ eU.hom := by
        have hr : Set.range (j ≫ G.target.left ≫ eU.hom) ⊆ Set.range ι := by
          rintro _ ⟨x, rfl⟩
          have hx : G.target.left (j x) ∈ Q₀ := x.2
          obtain ⟨a₀, ha₀⟩ := hx
          refine ⟨a₀, ?_⟩
          have h := congrArg eU.hom ha₀
          simp only [Scheme.Hom.comp_apply] at h ⊢
          have hc := congrArg (fun f : P ⟶ P => f.base (ι a₀)) eU.inv_hom_id
          change eU.hom.base (eU.inv.base (ι a₀)) = ι a₀ at hc
          exact hc.symm.trans h
        exact ⟨IsOpenImmersion.lift ι (j ≫ G.target.left ≫ eU.hom) hr,
          IsOpenImmersion.lift_fac _ _ _⟩
      obtain ⟨w1, hw1⟩ := (hsat T (j ≫ G.source.left ≫ eU.hom)
        (j ≫ G.target.left ≫ eU.hom) (hG_iso T j)).mpr hfac2
      intro r hr
      have hmem : (j ≫ G.source.left) ⟨r, hr⟩ ∈ Q₀ := by
        have hcomp : j ≫ G.source.left = w1 ≫ (ι ≫ eU.inv) := by
          have h := congrArg (· ≫ eU.inv) hw1
          simpa [Category.assoc] using h.symm
        rw [hcomp]
        exact ⟨w1 ⟨r, hr⟩, rfl⟩
      exact hmem
  -- Step 3: Extend `Q₀` to an invariant affine open cover `Q`, glue to `N`, and identify `N ≅ M`.
  have : IsAffine V := hV
  have : Etale (eU.hom ≫ gP) := by
    have := hgPet
    infer_instance
  have : IsSeparated (eU.hom ≫ gP) := by
    have := hgPsep
    infer_instance
  choose Qu hQuinv hQuaff hQumem using fun u : G.objects.left =>
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem_of_etale
      G (eU.hom ≫ gP) u
  let I : Type u := Option G.objects.left
  let i₀ : I := none
  let Q : I → G.objects.left.Opens := fun i =>
    match i with
    | none => Q₀
    | some u => Qu u
  have hQinv : ∀ i, IsInvariantOpen G (Q i) := fun i => by
    cases i with
    | none => exact hQ₀inv
    | some u => exact hQuinv u
  have hQaff : ∀ i, IsAffineOpen (Q i) := fun i => by
    cases i with
    | none => exact hQ₀aff
    | some u => exact hQuaff u
  have hcov : ∀ u : G.objects.left, ∃ i, u ∈ Q i := fun u => ⟨some u, hQumem u⟩
  obtain ⟨N, q, ιN, hιNopen, hιNrestrict, hpb, hqsurj, -⟩ :=
    exists_terminalGluedInvariantQuotient G Q hQinv hQaff hcov
  have hinvar : G.source.left ≫ eU.hom ≫ pM = G.target.left ≫ eU.hom ≫ pM := by
    rw [heU, Over.w G.source, Over.w G.target]
  obtain ⟨ψ, hψ⟩ := terminalGluedInvariantQuotient_iso_coarse Y' P vP hvP M c hc_init
    pM hpMmod G eU hrep Q hQinv hQaff hcov N q ιN hιNopen hιNrestrict hpb hqsurj hinvar
  -- Step 4: Compare `Uk` with `pieceSpec G Q hQinv i₀`.
  let eA : A ≅ (piece G Q hQinv i₀).objects.left := (ι ≫ eU.inv).isoOpensRange
  have heA_incl : eA.hom ≫ pieceIncl G Q hQinv i₀ = ι ≫ eU.inv :=
    Scheme.Hom.isoOpensRange_hom_ι (ι ≫ eU.inv)
  exact pieceOpen_compare_iso Y' M c P vP A ι O o a hcart ha ho Uk wk hwk_init qk
    hqmod ek pM hpMmod hcompat G eU hrep hG_iso i₀ Q hQinv hQaff eA heA_incl N q ιN hιNopen
    hιNrestrict ψ hψ

end HodgeAtoms.Stack
