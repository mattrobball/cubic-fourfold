module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.family_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.object_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover`:
in the pairwise double-chart setting of that node, with the saturated-piece coarse data
(scheme `S` with its finite flat surjective presentation `s` of the double chart, the
saturated affine open cover `A k` of `S`, the open substacks `O k` cut out by 2-cartesian
squares, the affine coarse schemes `Uk` with initial morphisms `wk`, integral surjective
comparisons `qk : A k ⟶ Uk`, and open-immersion comparison morphisms `ek : Uk ⟶ M`
compatible with `c`), the initial morphism `c` from the double chart factors through the
open subscheme `W` of `M` spanned by the images of the `ek`, and every point of `W` lies in
the image of some `ek`. Proof route: the pieces `O k` cover the double chart via the finite
flat surjective presentation `s` and the saturated cover of `S` by the `A k` (2-cartesian
squares for the inclusions), so `c` restricted to each piece factors through the
corresponding `ek`; glue over the union of the open images. In Lean: each `ek` is an open
immersion by hypothesis, the pieces `O k` are representably étale and cover the points of the
double chart (via `s`, the cover of `S` by the `A k`, and the 2-Cartesian squares), so
`familyDescent` glues the piece maps to the union, and the factorisation is checked on points
after pullback to the étale cover. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_factor_through_union"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_factorThroughUnion
    (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W' W'' : StackInGroupoids.{u})
    (hW' : IsAlgebraicStack W') (hW'' : IsAlgebraicStack W'')
    (V' V'' : Scheme.{u})
    (hV' : IsAffine V') (hV'' : IsAffine V'')
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v'' : StackInGroupoids.Hom (schemeStack V'') W'')
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv'' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W''),
      ∃ (R : SpaceRep v'' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (hf'_et : IsRepresentableWith (HoldsViaSome @Etale) f')
    (hf'_sep : IsRepresentableWith IsSeparatedHom f')
    (hf'_stab : IsStabilizerPreserving f')
    (hf''_et : IsRepresentableWith (HoldsViaSome @Etale) f'')
    (hf''_sep : IsRepresentableWith IsSeparatedHom f'')
    (hf''_stab : IsStabilizerPreserving f'')
    (U' U'' : Scheme.{u})
    (hU' : IsAffine U') (hU'' : IsAffine U'')
    (w' : StackInGroupoids.Hom W' (schemeStack U'))
    (w'' : StackInGroupoids.Hom W'' (schemeStack U''))
    (hw'_init : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw''_init : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom W'' (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U'' ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w'').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M))
    (hc_init : ∀ (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (mi : M ⟶ U') (mj : M ⟶ U'')
    (hmi : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')))
    (hmj : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'')))
    (S : Scheme.{u}) (qS : S ⟶ V')
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (K : Type u) (Ak : K → Scheme.{u}) (hAk : ∀ k, IsAffine (Ak k))
    (ι : ∀ k, Ak k ⟶ S)
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (Ak k)) (O k))
    (Uk : K → Scheme.{u})
    (wk : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (Uk k)))
    (qk : ∀ k, Ak k ⟶ Uk k) (ek : ∀ k, Uk k ⟶ M)
    (hqS_et : Etale qS) (hqS_sep : IsSeparated qS)
    (hmodfst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (s.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f''))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qS)).vcomp v')))
    (hs_rep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (Ak k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ Ak k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ Ak k, w ≫ ι k = u₂))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (ho_open : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (ha_fin : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (halg : ∀ k, IsAlgebraicStack (O k) ∧ IsAffine (Uk k))
    (hwinit : ∀ k (B : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace B)),
      ∃! δ : AlgSpace.ofScheme.obj (Uk k) ⟶ B,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (hqsurj : ∀ k, Surjective (qk k))
    (hmodawq : ∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a k).vcomp (wk k)) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (qk k)))))
    (hcompat : ∀ k, Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o k).vcomp c)
      ((wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ek k))))))
    (heopen : ∀ k, IsOpenImmersion (ek k)) :
    ∃ (Wopen : M.Opens)
      (cW : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack Wopen)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((cW).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))) c) ∧
        (∀ z : (Wopen : Scheme.{u}).carrier, ∃ k, ∃ y : (Uk k).carrier,
          (ek k).base y = Wopen.ι.base z) := by
  classical
  -- The open subscheme of `M` spanned by the images of the `ek`.
  set Wopen : M.Opens := ⨆ k, @Scheme.Hom.opensRange _ _ (ek k) (heopen k) with hWopen
  have hmemW : ∀ {x : M.carrier}, x ∈ Wopen.carrier →
      ∃ k, ∃ y : (Uk k).carrier, (ek k).base y = x := by
    intro x hx
    rw [hWopen] at hx
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hk
    exact ⟨k, y, hy⟩
  have hekW : ∀ k, ∃ g : Uk k ⟶ (Wopen : Scheme.{u}), g ≫ Wopen.ι = ek k := by
    intro k
    refine ⟨IsOpenImmersion.lift Wopen.ι (ek k) (fun y hy => ?_),
      IsOpenImmersion.lift_fac Wopen.ι (ek k) _⟩
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨(ek k).base x, by
      rw [hWopen]
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, Scheme.Hom.mem_opensRange.mpr ⟨x, rfl⟩⟩⟩, rfl⟩
  choose ekW hekW using hekW
  have hWcov : ∀ z : (Wopen : Scheme.{u}).carrier, ∃ k, ∃ y : (Uk k).carrier,
      (ek k).base y = Wopen.ι.base z := by
    intro z
    obtain ⟨k, y, hy⟩ := hmemW (x := z.1) z.2
    exact ⟨k, y, hy⟩
  -- Point of a scheme-valued object is unchanged by isomorphisms and modifications.
  have hpt_mod : ∀ {G : SchPseudofunctor.{u}} {S : Scheme.{u}}
      {α β : Pseudofunctor.StrongTrans G (schemeStack S).toSchPseudofunctor}
      (Γ : Pseudofunctor.StrongTrans.Modification α β) (T : Scheme.{u})
      (z : G.obj ⟨op T⟩),
      pt (yoneda.obj S) ((α.app ⟨op T⟩).toFunctor.obj z) =
        pt (yoneda.obj S) ((β.app ⟨op T⟩).toFunctor.obj z) :=
    fun Γ T z => hom_eq _ ((Γ.app ⟨op T⟩).toNatTrans.app z)
  -- The maps from the pieces to the open subscheme `Wopen`.
  let ψ : ∀ k, StackInGroupoids.Hom (O k)
      (ofAlgSpace (AlgSpace.ofScheme.obj (Wopen : Scheme.{u}))) :=
    fun k => (wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ekW k)))
  have hψ : ∀ k, ψ k =
      (wk k).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ekW k))) := fun k => rfl
  -- Postcomposition with `Wopen.ι` is injective on scheme points.
  have hinjW : ∀ (T : Scheme.{u})
      {a b : (yoneda.obj (Wopen : Scheme.{u})).obj (op T)},
      (yoneda.map Wopen.ι).app (op T) a = (yoneda.map Wopen.ι).app (op T) b → a = b := by
    intro T a b hab
    change a ≫ Wopen.ι = b ≫ Wopen.ι at hab
    exact (cancel_mono Wopen.ι).mp hab
  -- The point of `ψ k` at `z`, followed by `Wopen.ι`, is the point of `c` at `o k z`.
  have key : ∀ (k : K) (T : Scheme.{u}) (z : (O k).toSchPseudofunctor.obj ⟨op T⟩),
      (yoneda.map Wopen.ι).app (op T)
          (pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
            (((ψ k).app ⟨op T⟩).toFunctor.obj z)) =
        pt (yoneda.obj M) ((((o k).vcomp c).app ⟨op T⟩).toFunctor.obj z) := by
    intro k T z
    have hptψ : pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ k).app ⟨op T⟩).toFunctor.obj z) =
        (yoneda.map (ekW k)).app (op T)
          (pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)) := by
      rw [hψ k]
      change pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          ((((wk k).app ⟨op T⟩ ≫
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ekW k))).app ⟨op T⟩).toFunctor).obj z) = _
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (ekW k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)
    have hptc : pt (yoneda.obj M) ((((o k).vcomp c).app ⟨op T⟩).toFunctor.obj z) =
        (yoneda.map (ek k)).app (op T)
          (pt (yoneda.obj (Uk k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)) := by
      rw [hpt_mod (hcompat k).some T z]
      change pt (yoneda.obj M)
          ((((wk k).app ⟨op T⟩ ≫
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ek k))).app ⟨op T⟩).toFunctor).obj z) = _
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (ek k)) (((wk k).app ⟨op T⟩).toFunctor.obj z)
    rw [hptψ, hptc]
    rw [← hekW k, yoneda.map_comp]
    rfl
  have hAgreeψ : ∀ (k l : K) (T : Scheme.{u})
      (z : (O k).toSchPseudofunctor.obj ⟨op T⟩)
      (z' : (O l).toSchPseudofunctor.obj ⟨op T⟩)
      (e : ((o k).app ⟨op T⟩).toFunctor.obj z ≅ ((o l).app ⟨op T⟩).toFunctor.obj z'),
      pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ k).app ⟨op T⟩).toFunctor.obj z) =
        pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
          (((ψ l).app ⟨op T⟩).toFunctor.obj z') := by
    intro k l T z z' e
    apply hinjW T
    rw [key k T z, key l T z']
    change pt (yoneda.obj M)
        ((c.app ⟨op T⟩).toFunctor.obj (((o k).app ⟨op T⟩).toFunctor.obj z)) =
      pt (yoneda.obj M)
        ((c.app ⟨op T⟩).toFunctor.obj (((o l).app ⟨op T⟩).toFunctor.obj z'))
    exact hom_eq _ ((c.app ⟨op T⟩).toFunctor.mapIso e).hom
  -- Each `o k` is representably étale, from its representability by open immersions.
  have hf_et_o : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (o k) := by
    intro k
    rw [isRepresentableWith_iff]
    refine ⟨fun T => (O k).isGroupoid T,
      fun T => (twoFibreProductStack f' f'').isGroupoid T, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, he, hp⟩ := ho_open k T t
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    have hpre : yoneda.preimage (e.hom ≫ R.toBase) = p := by
      rw [he]
      exact yoneda.map_injective (yoneda.map_preimage (yoneda.map p))
    rw [hpre]
    haveI := hp
    infer_instance
  -- Every point of the double chart lies in the range of some piece `o k`:
  -- a geometric point lifts through `s` to a point of `S`, hence to some `Ak k`,
  -- and the 2-Cartesian square for that piece gives an object of `O k`.
  have hf_cov_o : ∀ x : dmFiniteTypeProperStacks.points (twoFibreProductStack f' f''),
      ∃ k, x ∈ Set.range (stackPointsMap (o k)) := by
    intro xpt
    induction xpt using Quot.ind with
    | mk a =>
      obtain ⟨S0, hS0, x0⟩ := a
      let tK := pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor S0 x0
      obtain ⟨R, Z, e, pZ, he, -, -, -, hsurj⟩ := hs_rep S0 tK
      obtain ⟨pt0⟩ := (isSpecOfField_subsingleton hS0).2
      haveI := hsurj
      obtain ⟨ζ, hζ⟩ := Scheme.Hom.surjective pZ pt0
      let yZ : R.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
      let cR := R.objOf yZ
      have hbase : R.toBase.app (op Z) yZ = pZ := by
        show (e.hom ≫ R.toBase).app (op Z) (𝟙 Z) = pZ
        rw [he]
        simp
      have hsnd : cR.snd = ULift.up (Discrete.mk pZ) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S0) (op Z)).injective
        show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S0) (op Z) cR.snd = _
        rw [← SpaceRep.toBase_app]
        exact hbase
      let zS : Z ⟶ S := pt (yoneda.obj S) cR.fst
      obtain ⟨k, α, hα⟩ := hιcov (zS.base ζ)
      obtain ⟨ℓ, hℓfst, hℓsnd⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := zS) (g := ι k) ζ α hα.symm
      let L : Scheme.{u} := Spec ((Limits.pullback zS (ι k)).residueField ℓ)
      have hL : IsSpecOfField L :=
        ⟨(Limits.pullback zS (ι k)).residueField ℓ, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let gPB : L ⟶ Limits.pullback zS (ι k) :=
        (Limits.pullback zS (ι k)).fromSpecResidueField ℓ
      let gZ : L ⟶ Z := gPB ≫ Limits.pullback.fst zS (ι k)
      let gA : L ⟶ Ak k := gPB ≫ Limits.pullback.snd zS (ι k)
      let wS : L ⟶ S := gZ ≫ zS
      have hwS : gA ≫ ι k = wS := by
        simp only [wS, gZ, gA, Category.assoc]
        rw [Limits.pullback.condition]
      let zO : (O k).toSchPseudofunctor.obj ⟨op L⟩ :=
        ((a k).app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk gA))
      obtain ⟨cell⟩ := (hcart k).twoCell
      let e1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op L⟩)).app
        (ULift.up (Discrete.mk gA))
      have hfst : ((schemeStack S).toSchPseudofunctor.map gZ.op.toLoc).toFunctor.obj cR.fst =
          ULift.up (Discrete.mk wS) := by
        have hfsteq : cR.fst = ULift.up (Discrete.mk zS) := by
          apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op Z)).injective
          rfl
        rw [hfsteq]
        rfl
      have hsndL : (tK.app ⟨op L⟩).toFunctor.obj
            (((schemeStack S0).toSchPseudofunctor.map gZ.op.toLoc).toFunctor.obj cR.snd) =
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 := by
        rw [hsnd]
        rfl
      let iso1 : ((o k).app ⟨op L⟩).toFunctor.obj zO ≅
          (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) :=
        e1 ≪≫ eqToIso (show (s.app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk (gA ≫ ι k))) =
          (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) from by rw [hwS])
      let iso2 : (s.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk wS)) ≅
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 :=
        Functor.mapIso (s.app ⟨op L⟩).toFunctor (eqToIso hfst).symm ≪≫
          (s.naturalityObjIso gZ.op.toLoc cR.fst) ≪≫
          Functor.mapIso ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            gZ.op.toLoc).toFunctor cR.iso ≪≫
          (tK.naturalityObjIso gZ.op.toLoc cR.snd).symm ≪≫ eqToIso hsndL
      let isoall : ((o k).app ⟨op L⟩).toFunctor.obj zO ≅
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 := iso1 ≪≫ iso2
      let iso'' : ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            (𝟙 L).op.toLoc).toFunctor.obj (((o k).app ⟨op L⟩).toFunctor.obj zO) ≅
          ((twoFibreProductStack f' f'').toSchPseudofunctor.map
            (gZ ≫ pZ).op.toLoc).toFunctor.obj x0 :=
        ((Cat.Hom.toNatIso ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId
            ⟨op L⟩)).app (((o k).app ⟨op L⟩).toFunctor.obj zO)) ≪≫ isoall
      refine ⟨k, Quot.mk _ ⟨L, hL, zO⟩, ?_⟩
      rw [stackPointsMap_mk]
      exact StackPoints.mk_eq_mk.mpr (Relation.EqvGen.rel _ _ (StackPoints.rel_iff.mpr
        ⟨L, hL, 𝟙 L, gZ ≫ pZ, ⟨iso''⟩⟩))
  -- Etale-local lifts to the pieces, and descent of the piece maps to `Wopen`.
  have hLiftO := glue_wellNighAffine_coarseSpaces_objectLift
    (twoFibreProductStack f' f'') O o hf_et_o hf_cov_o
  obtain ⟨cW0, hcW0⟩ := glue_wellNighAffine_coarseSpaces_familyDescent
    (twoFibreProductStack f' f'') O o hLiftO
    (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})) ψ hAgreeψ
  -- The descended map followed by `Wopen.ι` has the same points as `c`:
  -- check after pullback to a piece of the étale cover, where it is `c` by `hcW0` and `key`.
  have hptEq : ∀ (T : Scheme.{u})
      (x : (twoFibreProductStack f' f'').toSchPseudofunctor.obj ⟨op T⟩),
      pt (yoneda.obj M)
          ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
            ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj M) ((c.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨J, U, idx, φ, hEt, hCov, hLiftx⟩ := hLiftO T x
    have hpull : ∀ q, (yoneda.obj M).map (φ q).op
          (pt (yoneda.obj M)
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op T⟩).toFunctor.obj x)) =
        (yoneda.obj M).map (φ q).op
          (pt (yoneda.obj M) ((c.app ⟨op T⟩).toFunctor.obj x)) := by
      intro q
      obtain ⟨z, ⟨ej⟩⟩ := hLiftx q
      have step1 : pt (yoneda.obj M)
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack f' f'').toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) =
          pt (yoneda.obj M)
            ((((o (idx q)).vcomp
              ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))).app
                ⟨op (U q)⟩).toFunctor.obj z) :=
        hom_eq _ ((((cW0).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.mapIso ej.symm).hom
      have step2 : pt (yoneda.obj M)
            ((((o (idx q)).vcomp
              ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))).app
                ⟨op (U q)⟩).toFunctor.obj z) =
          pt (yoneda.obj M)
            ((((o (idx q)).vcomp c).app ⟨op (U q)⟩).toFunctor.obj z) := by
        have Γ1 : Pseudofunctor.StrongTrans.Modification
            (((o (idx q)).vcomp cW0).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)))
            ((ψ (idx q)).vcomp
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))) := by
          letI : Category (StackInGroupoids.Hom (O (idx q))
              (ofAlgSpace (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})))) :=
            Pseudofunctor.StrongTrans.homCategory
          exact (Pseudofunctor.StrongTrans.whiskerRight (hcW0 (idx q)).some.hom
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).as
        have h2a := hpt_mod Γ1 (U q) z
        have h2c : pt (yoneda.obj M)
              ((((ψ (idx q)).vcomp
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
                  ⟨op (U q)⟩).toFunctor.obj z) =
            (yoneda.map Wopen.ι).app (op (U q))
              (pt (AlgSpace.ofScheme.obj (Wopen : Scheme.{u})).obj
                (((ψ (idx q)).app ⟨op (U q)⟩).toFunctor.obj z)) := by
          change pt (yoneda.obj M)
              ((((ψ (idx q)).app ⟨op (U q)⟩ ≫
                (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι)).app
                  ⟨op (U q)⟩).toFunctor).obj z) = _
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
            (yoneda.map Wopen.ι) (((ψ (idx q)).app ⟨op (U q)⟩).toFunctor.obj z)
        exact h2a.trans (h2c.trans (key (idx q) (U q) z))
      have step3 : pt (yoneda.obj M)
            ((((o (idx q)).vcomp c).app ⟨op (U q)⟩).toFunctor.obj z) =
          pt (yoneda.obj M)
            ((c.app ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack f' f'').toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) :=
        hom_eq _ ((c.app ⟨op (U q)⟩).toFunctor.mapIso ej).hom
      have e1 : (yoneda.obj M).map (φ q).op
            (pt (yoneda.obj M)
              ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
                ⟨op T⟩).toFunctor.obj x)) =
          pt (yoneda.obj M)
            ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
              ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack f' f'').toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) := by
        rw [← pt_map]
        exact hom_eq _ ((((cW0).vcomp
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).naturalityObjIso
              (φ q).op.toLoc x).symm).hom
      have e2 : pt (yoneda.obj M)
            ((c.app ⟨op (U q)⟩).toFunctor.obj
                (((twoFibreProductStack f' f'').toSchPseudofunctor.map
                  (φ q).op.toLoc).toFunctor.obj x)) =
          (yoneda.obj M).map (φ q).op
            (pt (yoneda.obj M) ((c.app ⟨op T⟩).toFunctor.obj x)) :=
        (hom_eq _ ((c.naturalityObjIso (φ q).op.toLoc x)).hom).trans
          (pt_map (yoneda.obj M) (φ q) _)
      exact e1.trans (step1.trans (step2.trans (step3.trans e2)))
    have hSheafM : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj M) :=
      (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology (yoneda.obj M)).1
        (AlgSpace.ofScheme.obj M).property.isSheaf
    have hSF : (Presieve.ofArrows U φ).IsSheafFor (yoneda.obj M) := by
      have hMem : Presieve.ofArrows U φ ∈
          Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T :=
        (Scheme.ofArrows_mem_precoverage_iff _).2
          ⟨hCov, fun j => ⟨(Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.1,
            (Etale.iff_flat_and_formallyUnramified).1 (hEt j) |>.2.2⟩⟩
      exact hSheafM.isSheafFor_of_mem_precoverage hMem
    set a := pt (yoneda.obj M)
      ((((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))).app
        ⟨op T⟩).toFunctor.obj x) with ha
    set b := pt (yoneda.obj M) ((c.app ⟨op T⟩).toFunctor.obj x) with hb
    have hcomp : Presieve.Arrows.Compatible (P := yoneda.obj M) (π := φ)
        (fun r => (yoneda.obj M).map (φ r).op a) := by
      intro i1 i2 Z g1 g2 hg
      simp only [← Functor.map_comp_apply, ← op_comp, hg]
    obtain ⟨q, hqAmal, hqUniq⟩ := hSF hcomp.familyOfElements
      hcomp.familyOfElements_compatible
    have haAmal : hcomp.familyOfElements.IsAmalgamation a :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj M)
        (π := φ) (x := hcomp.familyOfElements) (t := a)).2 fun j =>
        (hcomp.familyOfElements_ofArrows_mk j).symm
    have hbAmal : hcomp.familyOfElements.IsAmalgamation b :=
      (Presieve.FamilyOfElements.isAmalgamation_iff_ofArrows (P := yoneda.obj M)
        (π := φ) (x := hcomp.familyOfElements) (t := b)).2 fun j =>
        Eq.trans (Eq.symm (hpull j)) (Eq.symm (hcomp.familyOfElements_ofArrows_mk j))
    exact (hqUniq a haAmal).trans (hqUniq b hbAmal).symm
  refine ⟨Wopen, cW0, ?_, hWcov⟩
  letI : Category (StackInGroupoids.Hom (twoFibreProductStack f' f'')
      (schemeStack M)) :=
    Pseudofunctor.StrongTrans.homCategory
  let eIso : @Iso (StackInGroupoids.Hom (twoFibreProductStack f' f'')
        (schemeStack M))
      Pseudofunctor.StrongTrans.homCategory
      ((cW0).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Wopen.ι))) c :=
    Pseudofunctor.StrongTrans.isoMk (fun a => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x => Pseudofunctor.ofPresheaf.isoMk (X := a.as) (hptEq a.as.unop x))
      (fun φ => by
        have hd : IsDiscrete
            ((Pseudofunctor.toOplax (schemeStack M).toSchPseudofunctor).obj a) :=
          StackInGroupoids.isDiscrete_ofSheaf_obj _ _
        exact Subsingleton.elim _ _)))
      (fun {a b} _g => by ext x; exact Discrete.hom_eq)
  exact ⟨eIso.hom.as⟩

end HodgeAtoms.Stack
