module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.EtaleGroupoidQuotientGlue
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.descent_along_local_lifts
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target_separated_cover_atlas_glue_iso_stack_hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.atlas_glue_iso_descended_comp_r_mod
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.atlas_glue_iso_piece_maps_glue
import StacksFrontier.AlgebraicGeometry.OpensCoverHom
import StacksFrontier.AlgebraicGeometry.Descent.PreimageOpenOfIsPullback

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Stacks.Groupoids Stacks.Morphisms
open _root_.Stacks.AlgebraicGeometry.GroupoidScheme.InvariantCoverGlue
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Identification of the terminal glued invariant quotient with the coarse scheme
(Tag 0DUS, atlas step): in the atlas situation, with `G` the relation groupoid scheme
of the presentation `a` (object scheme identified with `P` by `eU`), `Q` an invariant
affine open cover, and `N`, `q`, `ι` the glued invariant quotient of the bridge lemma
`exists_terminalGluedInvariantQuotient` (chart squares pullbacks), the glued quotient
is isomorphic to the coarse scheme `M`, compatibly with `pP`. Route: `q` is invariant
under source and target (checked on the pieces); descent along `a`
(`descentAlongLocalLifts`, local lifts from `ha`, descent isomorphisms from `hrep` and
invariance) gives `W ⟶ h_N`, and initiality `hc_init` gives the unique map `M ⟶ N`;
conversely `pP` transported along `eU` is invariant, so the categorical-quotient
property on each affine piece
(`existsUnique_comp_objectsToInvariantSpectrum_scheme`) gives `N_i ⟶ M`, glued over
the charts by the pullback squares to `N ⟶ M`; both composites are identities by the
two uniqueness statements, and the compatibility is the pointwise uniqueness of
modifications into a scheme stack. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_well_nigh_affine_target_separated_cover_atlas_glue_iso"]
theorem terminalGluedInvariantQuotient_iso_coarse
    (W : StackInGroupoids.{u}) (P : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack P) W)
    (ha : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom W (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (pP : P ⟶ M)
    (hmodp : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a).vcomp c)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pP))))
    {B : Scheme.{u}} (G : GroupoidScheme B)
    [IsFiniteLocallyFree G.source.left] [IsFiniteLocallyFree G.target.left]
    (eU : G.objects.left ≅ P)
    (hrep : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ P),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp a).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp a).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ∃ w : T ⟶ G.arrows.left,
        w ≫ G.source.left = u₁ ≫ eU.inv ∧ w ≫ G.target.left = u₂ ≫ eU.inv)
    {I : Type u} (Q : I → G.objects.left.Opens) (hQ : ∀ i, IsInvariantOpen G (Q i))
    (hQa : ∀ i, IsAffineOpen (Q i))
    (hcov : ∀ w, ∃ i, w ∈ Q i)
    (N : Scheme.{u}) (q : G.objects.left ⟶ N)
    (ι : ∀ i, pieceSpec G Q hQ i ⟶ N)
    (hιopen : ∀ i, IsOpenImmersion (ι i))
    (hιrestrict : ∀ i, pieceIncl G Q hQ i ≫ q = pieceQuot G Q hQ i ≫ ι i)
    (hpb : ∀ i, IsPullback (pieceIncl G Q hQ i) (pieceQuot G Q hQ i) q (ι i))
    (hqsurj : Surjective q)
    (hinvar : G.source.left ≫ eU.hom ≫ pP = G.target.left ≫ eU.hom ≫ pP) :
    ∃ ψ : N ≅ M, eU.inv ≫ q ≫ ψ.hom = pP := by
  classical
  -- The glued quotient map `q` is invariant, checked on the pieces.
  have hqinv : G.source.left ≫ q = G.target.left ≫ q := by
    let cover : G.objects.left.OpenCover :=
      Scheme.Cover.mkOfCovers I (fun i => (piece G Q hQ i).objects.left)
        (pieceIncl G Q hQ)
        (fun w => (hcov w).imp fun _ hi => ⟨⟨w, hi⟩, rfl⟩)
        (fun _ => inferInstance)
    refine Scheme.Cover.hom_ext (cover.pullback₁ G.source.left) _ _ fun i => ?_
    have hP := Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_restrictInvariantOpenHom_source G (Q i) (hQ i)
    have hT := Stacks.AlgebraicGeometry.GroupoidScheme.isPullback_restrictInvariantOpenHom_target G (Q i) (hQ i)
    change pullback.fst G.source.left (pieceIncl G Q hQ i) ≫ _ =
      pullback.fst G.source.left (pieceIncl G Q hQ i) ≫ _
    rw [← hP.isoPullback_inv_fst, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, hP.w, ← Category.assoc _ G.target.left, hT.w, Category.assoc,
      Category.assoc]
    simp only [hιrestrict i]
    exact congrArg (· ≫ ι i)
      (Stacks.AlgebraicGeometry.GroupoidScheme.target_comp_objectsToInvariantSpectrum (piece G Q hQ i)).symm
  -- Local lifts through `a`, from the representing schemes supplied by `ha`.
  have hlift : ∀ {T : Scheme.{u}} (w : W.toSchPseudofunctor.obj (.mk (op T))),
      ∃ (V : Scheme.{u}) (e : V ⟶ T) (s : V ⟶ P),
        Flat e ∧ LocallyOfFinitePresentation e ∧ Surjective e ∧
        Nonempty ((a.app (.mk (op V))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (V ⟶ P)) from ⟨⟨s⟩⟩) ≅
          (W.toSchPseudofunctor.map e.op.toLoc).toFunctor.obj w) := by
    intro T w
    let tι : (schemeStack T).toSchPseudofunctor.StrongTrans W.toSchPseudofunctor :=
      pointTrans W.toSchPseudofunctor T w
    obtain ⟨R, Z, eZ, p, hp, -, hflat, hlfp, hsurj⟩ := ha T tι
    let ξ : R.space.obj (op Z) := eZ.hom.app (op Z) (𝟙 Z)
    let cZ := R.objOf ξ
    have hsndpt : pt (yoneda.obj T) cZ.snd = p := by
      have h1 : R.toBase.app (op Z) ξ = p := by
        have h2 := congrArg
          (fun k : yoneda.obj Z ⟶ yoneda.obj T => k.app (op Z) (𝟙 Z)) hp
        simpa [ξ] using h2
      rw [SpaceRep.toBase_app] at h1
      exact h1
    have hyZ : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w := by
      have h1 : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
          (W.toSchPseudofunctor.map (pt (yoneda.obj T) cZ.snd).op.toLoc).toFunctor.obj w := rfl
      rw [hsndpt] at h1
      exact h1
    exact ⟨Z, p, pt (yoneda.obj P) cZ.fst, hflat, hlfp, hsurj,
      ⟨cZ.iso ≪≫ eqToIso hyZ⟩⟩
  -- Descent data for `q`: two points of `P` with isomorphic images in `W` are related
  -- by an arrow of `G` (`hrep`), and `q` coequalizes source and target.
  let ψN : StackInGroupoids.Hom (schemeStack P) (schemeStack N) :=
    ofPresheafHom (yoneda.map (eU.inv ≫ q))
  have hsubN : ∀ {T : Scheme.{u}}
      {x y : (schemeStack N).toSchPseudofunctor.obj (.mk (op T))} (f g : x ⟶ y), f = g := by
    intro T x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  let θ : ∀ {T : Scheme.{u}}
      {a₁ b₁ : (schemeStack P).toSchPseudofunctor.obj (.mk (op T))},
      ((a.app (.mk (op T))).toFunctor.obj a₁ ≅
        (a.app (.mk (op T))).toFunctor.obj b₁) →
      ((ψN.app (.mk (op T))).toFunctor.obj a₁ ≅
        (ψN.app (.mk (op T))).toFunctor.obj b₁) := by
    intro T a₁ b₁ e
    have hex := hrep T (pt (yoneda.obj P) a₁) (pt (yoneda.obj P) b₁) ⟨e⟩
    let w := hex.choose
    have hws : w ≫ G.source.left = pt (yoneda.obj P) a₁ ≫ eU.inv := hex.choose_spec.1
    have hwt : w ≫ G.target.left = pt (yoneda.obj P) b₁ ≫ eU.inv := hex.choose_spec.2
    refine Pseudofunctor.ofPresheaf.isoMk (X := op T) ?_
    simp only [ψN, ofPresheafHom]
    show pt (yoneda.obj P) a₁ ≫ (eU.inv ≫ q) = pt (yoneda.obj P) b₁ ≫ (eU.inv ≫ q)
    calc pt (yoneda.obj P) a₁ ≫ (eU.inv ≫ q)
        = w ≫ G.source.left ≫ q := by
          rw [← Category.assoc, ← hws, Category.assoc]
      _ = w ≫ G.target.left ≫ q := by rw [hqinv]
      _ = pt (yoneda.obj P) b₁ ≫ (eU.inv ≫ q) := by
          rw [← Category.assoc (pt (yoneda.obj P) b₁) eU.inv q, ← hwt, Category.assoc]
  obtain ⟨hN, ηN, -, -⟩ := descentAlongLocalLifts a ψN hlift θ
    (by intro T' T f a₁ b₁ e; exact hsubN _ _)
    (by intro T a₁ b₁ c₁ e₁ e₂; apply Iso.ext; exact hsubN _ _)
  -- Initiality of `c` gives the map `sMap : M ⟶ N` with `c ≫ sMap ≅ hN`.
  obtain ⟨dN, hdNmod, -⟩ := hc_init (AlgSpace.ofScheme.obj N)
    (ofAlgSpace_ofScheme_eq_schemeStack N ▸ hN)
  let sMap : M ⟶ N := yoneda.preimage dN.hom
  have hsmap : yoneda.map sMap = dN.hom := yoneda.map_preimage dN.hom
  have hmod_cs : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp (ofPresheafHom (yoneda.map sMap))) hN) := by
    have h := hdNmod
    rw [← hsmap] at h
    exact h
  -- Compatibility of `sMap` with `pP`, by cancelling modifications along `a`.
  have hpPs : pP ≫ sMap = eU.inv ≫ q := by
    obtain ⟨mod_cs⟩ := hmod_cs
    obtain ⟨mod_p⟩ := hmodp
    have step1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((a.vcomp c).vcomp (ofPresheafHom (yoneda.map sMap))) ψN) :=
      ⟨((Pseudofunctor.StrongTrans.associator a c
          (ofPresheafHom (yoneda.map sMap))).hom.as).vcomp
        (((Pseudofunctor.StrongTrans.whiskerLeft a ⟨mod_cs⟩).as).vcomp ηN)⟩
    have step2 : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((a.vcomp c).vcomp (ofPresheafHom (yoneda.map sMap)))
        ((ofPresheafHom (yoneda.map pP)).vcomp (ofPresheafHom (yoneda.map sMap)))) :=
      ⟨(Pseudofunctor.StrongTrans.whiskerRight ⟨mod_p⟩ _).as⟩
    have step3 := nonempty_modification_trans
      (nonempty_modification_symm_stack (G := schemeStack N) step2) step1
    obtain ⟨mod3⟩ := step3
    have mod4 : Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.ofPresheafMap (yoneda.map pP ≫ yoneda.map sMap))
        (Pseudofunctor.ofPresheafMap (yoneda.map (eU.inv ≫ q))) :=
      (Pseudofunctor.ofPresheafMapComp _ _).hom.as.vcomp mod3
    have hα := Pseudofunctor.eq_of_ofPresheafMap_modification mod4
    have h2 := congrArg (fun α => α.app (op P) (𝟙 P)) hα
    simpa using h2
  -- Invariance on a piece, transported from invariance for `G`.
  have hpiece_inv : ∀ (i : I) {T : Scheme.{u}} (g : G.objects.left ⟶ T),
      G.target.left ≫ g = G.source.left ≫ g →
      (piece G Q hQ i).target.left ≫ (pieceIncl G Q hQ i ≫ g) =
        (piece G Q hQ i).source.left ≫ (pieceIncl G Q hQ i ≫ g) := by
    intro i T g hg
    have hsrc := (restrictInvariantOpenHom G (Q i) (hQ i)).map_source_left
    have htgt := (restrictInvariantOpenHom G (Q i) (hQ i)).map_target_left
    calc (piece G Q hQ i).target.left ≫ (pieceIncl G Q hQ i ≫ g)
        = (restrictInvariantOpenHom G (Q i) (hQ i)).mapArrows.left ≫
            (G.target.left ≫ g) := by
          simp only [← Category.assoc]
          rw [← htgt]
      _ = (restrictInvariantOpenHom G (Q i) (hQ i)).mapArrows.left ≫
            (G.source.left ≫ g) := congrArg _ hg
      _ = (piece G Q hQ i).source.left ≫ (pieceIncl G Q hQ i ≫ g) := by
          simp only [← Category.assoc]
          rw [hsrc]
  -- The categorical-quotient property on each piece.
  have hexpick : ∀ (i : I) {T : Scheme.{u}} (g : (piece G Q hQ i).objects.left ⟶ T),
      (piece G Q hQ i).target.left ≫ g = (piece G Q hQ i).source.left ≫ g →
      ∃! χ : pieceSpec G Q hQ i ⟶ T, pieceQuot G Q hQ i ≫ χ = g := by
    intro i T g hg
    have := piece_isAffine_objects G Q hQ hQa i
    have := piece_isAffine_arrows G Q hQ hQa i
    have := piece_flf_source G Q hQ i
    have := piece_flf_target G Q hQ i
    exact Stacks.AlgebraicGeometry.GroupoidScheme.existsUnique_comp_objectsToInvariantSpectrum_scheme
      (piece G Q hQ i) g hg
  let χ : ∀ i, pieceSpec G Q hQ i ⟶ M := fun i =>
    (hexpick i (pieceIncl G Q hQ i ≫ eU.hom ≫ pP)
      (hpiece_inv i (eU.hom ≫ pP) hinvar.symm)).choose
  have hχ : ∀ i, pieceQuot G Q hQ i ≫ χ i =
      pieceIncl G Q hQ i ≫ eU.hom ≫ pP := fun i =>
    (hexpick i (pieceIncl G Q hQ i ≫ eU.hom ≫ pP)
      (hpiece_inv i (eU.hom ≫ pP) hinvar.symm)).choose_spec.1
  obtain ⟨r, hιr, hqr⟩ := pieceMaps_glue G Q hQ hQa hcov N q ι hιopen hιrestrict
    hpb hqsurj eU pP χ hχ
  -- The composite `χ i ≫ sMap` is the chart `ι i`, by uniqueness on the piece.
  have hχs : ∀ i, χ i ≫ sMap = ι i := by
    intro i
    refine (hexpick i (pieceIncl G Q hQ i ≫ q)
      (hpiece_inv i q hqinv.symm)).unique ?_ ?_
    · calc pieceQuot G Q hQ i ≫ (χ i ≫ sMap)
          = pieceIncl G Q hQ i ≫ eU.hom ≫ pP ≫ sMap := by
            rw [← Category.assoc, hχ i]
            simp only [Category.assoc]
        _ = pieceIncl G Q hQ i ≫ q := by
            rw [hpPs, ← Category.assoc eU.hom eU.inv q, Iso.hom_inv_id,
              Category.id_comp]
    · exact (hιrestrict i).symm
  have hrs : r ≫ sMap = 𝟙 N := by
    let coverN : N.OpenCover :=
      Scheme.Cover.mkOfCovers I (fun i => pieceSpec G Q hQ i) ι
        (by
          intro x
          obtain ⟨w, rfl⟩ := (surjective_iff q).mp hqsurj x
          obtain ⟨i, hi⟩ := hcov w
          have h := congrArg (fun f : (piece G Q hQ i).objects.left ⟶ N => f ⟨w, hi⟩) (hιrestrict i)
          exact ⟨i, pieceQuot G Q hQ i ⟨w, hi⟩, h.symm⟩)
        (fun i => hιopen i)
    refine Scheme.Cover.hom_ext coverN _ _ fun i => ?_
    change ι i ≫ (r ≫ sMap) = ι i ≫ 𝟙 N
    rw [← Category.assoc, hιr i, hχs i, Category.comp_id]
  -- The descended map followed by `r` is identified with `c`.
  have hmod_hr : Nonempty (Pseudofunctor.StrongTrans.Modification
      (hN.vcomp (ofPresheafHom (yoneda.map r))) c) :=
    nonempty_modification_of_eq (schemeStackHom_eq_of_localLifts hlift
      (descendedComp_mod_along ηN hqr hmodp rfl))
  have hsr : sMap ≫ r = 𝟙 M := by
    obtain ⟨mod_cs⟩ := hmod_cs
    obtain ⟨mod_hr'⟩ := hmod_hr
    have hcand_id : Nonempty (Pseudofunctor.StrongTrans.Modification
        (c.vcomp (ofPresheafHom (AlgSpace.ofScheme.map (𝟙 M)).hom)) c) := by
      rw [AlgSpace.ofScheme_map_hom]
      exact ⟨(Pseudofunctor.StrongTrans.whiskerLeft c
        (Pseudofunctor.ofPresheafMapId (yoneda.obj M)).hom).as.vcomp
        (Pseudofunctor.StrongTrans.rightUnitor c).hom.as⟩
    have hcand_sr : Nonempty (Pseudofunctor.StrongTrans.Modification
        (c.vcomp (ofPresheafHom (AlgSpace.ofScheme.map (sMap ≫ r)).hom)) c) := by
      rw [AlgSpace.ofScheme_map_hom, yoneda.map_comp]
      exact ⟨((Pseudofunctor.StrongTrans.whiskerLeft c
        (Pseudofunctor.ofPresheafMapComp (yoneda.map sMap)
          (yoneda.map r)).hom).as.vcomp
        (Pseudofunctor.StrongTrans.associator c (ofPresheafHom (yoneda.map sMap))
          (ofPresheafHom (yoneda.map r))).inv.as).vcomp
        ((Pseudofunctor.StrongTrans.whiskerRight ⟨mod_cs⟩ _).as.vcomp mod_hr')⟩
    have huniq := hc_init (AlgSpace.ofScheme.obj M)
      (ofAlgSpace_ofScheme_eq_schemeStack M ▸ c)
    have heq := huniq.unique hcand_sr hcand_id
    have h3 := congrArg (fun d => d.hom) heq
    rw [AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_map_hom] at h3
    have h4 := congrArg yoneda.preimage h3
    rw [CategoryTheory.Functor.preimage_map, CategoryTheory.Functor.preimage_map] at h4
    exact h4
  refine ⟨⟨r, sMap, hrs, hsr⟩, ?_⟩
  show eU.inv ≫ q ≫ r = pP
  calc eU.inv ≫ q ≫ r = eU.inv ≫ (eU.hom ≫ pP) := by rw [hqr]
    _ = pP := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end HodgeAtoms.Stack
