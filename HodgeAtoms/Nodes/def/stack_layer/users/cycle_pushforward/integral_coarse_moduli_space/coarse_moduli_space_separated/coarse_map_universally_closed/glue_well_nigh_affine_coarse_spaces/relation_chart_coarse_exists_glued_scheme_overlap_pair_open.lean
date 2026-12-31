module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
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
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_coarse_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_projections_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_second_immersion

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The open-overlap-scheme step for the pairwise overlap coarse scheme: given the
atlas `P i j` with its tautological objects, the range of `πi ≫ qq i` in `U i` is open
(saturation), giving `V i j` openly immersing into `U i`, and symmetrically into
`U j`; the atlas maps to `V i j` surjectively with injective stalk maps. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpen
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
        ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
      pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
        πi i j ≫ qq i ∧
      pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
        πj i j ≫ qq j ∧
      zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πi i j))) ∧
      zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πj i j)))) :
    ∃ (V : K → K → Scheme.{u})
      (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
      (q : ∀ i j, P i j ⟶ V i j),
      (∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j)) ∧
      ∀ i j, Surjective (q i j) ∧
        (∀ x, Function.Injective ((q i j).stalkMap x)) ∧
        q i j ≫ f i j = πi i j ≫ qq i ∧ q i j ≫ g i j = πj i j ≫ qq j := by
  classical
  -- Each piece `O k` is an algebraic stack: the finite flat atlas `a k` gives a
  -- smooth atlas by `finiteInertia_sliceQuotientAlgebraic_smoothAtlas`.
  have hW : ∀ k, IsAlgebraicStack (O k) := by
    intro k
    have hflat : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
        (a k) := by
      refine ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => ?_⟩
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hfin k T t
      refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
      rw [hcomm]
      have hpre : yoneda.preimage (yoneda.map p) = p := by simp
      rw [hpre]
      exact ⟨hFlat, hLfp⟩
    have hsurj : IsRepresentableWith (HoldsViaSome @Surjective) (a k) := by
      refine ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => ?_⟩
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hfin k T t
      refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
      rw [hcomm]
      have hpre : yoneda.preimage (yoneda.map p) = p := by simp
      rw [hpre]
      exact hSurj
    obtain ⟨S⟩ := finiteInertia_sliceQuotientAlgebraic_smoothAtlas (A k) (O k) (a k)
      hflat hsurj
    exact SmoothAtlas.isAlgebraicStack (O k) S
  have hC1 := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenCoarseSpec
    K A hA O hW a hfin U w hwinit qq hqq
  have hπ := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenProjectionsOpen
    S K A ι hιopen P πi πj hfac huniv
  have hsat2 := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturation
    X W' W'' f' f'' S s K A hA ι hιopen hsat O o a hcart hfin U w hwinit qq hqq hW
    (fun k => by
      obtain ⟨R, G, d, -, -, -, -, haff, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hC1 k
      exact haff)
    P πi πj hfac huniv
  -- The coarse maps are injective on stalks, by injectivity on all opens.
  have hqqstalk : ∀ k (x : (A k).carrier), Function.Injective ((qq k).stalkMap x) := by
    intro k x
    obtain ⟨R, G, d, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hstalkK⟩ := hC1 k
    exact hstalkK x
  -- The pairwise overlap data, one pair at a time.
  have hpair : ∀ i j, ∃ (V : Scheme.{u}) (f : V ⟶ U i) (g : V ⟶ U j) (q : P i j ⟶ V),
      IsOpenImmersion f ∧ IsOpenImmersion g ∧ Surjective q ∧
      (∀ x, Function.Injective (q.stalkMap x)) ∧
      q ≫ f = πi i j ≫ qq i ∧ q ≫ g = πj i j ≫ qq j := by
    intro i j
    obtain ⟨Ri, Gi, di, -, hint_i, hsurj_i, happ_i, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hC1 i
    haveI := (hπ i j).1
    have hopenrange : IsOpen (Set.range ((πi i j ≫ qq i).base)) := by
      have h := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturatedImage
        hint_i hsurj_i (IsOpenImmersion.isOpen_range (πi i j))
        (fun x y hxy => (hsat2 i j).1 x y hxy)
      simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] using h
    set Ov : (U i).Opens := ⟨Set.range ((πi i j ≫ qq i).base), hopenrange⟩ with hOvdef
    have hfrange : Set.range Ov.ι.base = Set.range ((πi i j ≫ qq i).base) := by
      ext z
      constructor
      · rintro ⟨⟨z, hz⟩, rfl⟩
        exact hz
      · intro hz
        exact ⟨⟨z, hz⟩, rfl⟩
    set qij := IsOpenImmersion.lift Ov.ι (πi i j ≫ qq i) (le_of_eq hfrange.symm) with hqijdef
    have hfac1 : qij ≫ Ov.ι = πi i j ≫ qq i := IsOpenImmersion.lift_fac ..
    have hqsurj : Surjective qij := by
      refine ⟨fun v => ?_⟩
      obtain ⟨p, hp⟩ := v.property
      refine ⟨p, ?_⟩
      apply Subtype.ext
      show Ov.ι.base (qij.base p) = v.val
      have h1 : Ov.ι.base (qij.base p) = (πi i j ≫ qq i).base p := by
        have h2 := congrArg (fun f : P i j ⟶ U i => f.base p) hfac1
        simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply] using h2
      rw [h1]
      exact hp
    have hqstalk : ∀ x, Function.Injective (qij.stalkMap x) := by
      intro x
      have hcompinj : Function.Injective ((πi i j ≫ qq i).stalkMap x) := by
        rw [Scheme.Hom.stalkMap_comp]
        intro a b hab
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, RingHom.comp_apply] at hab
        have hpiinj : Function.Injective ((πi i j).stalkMap x).hom :=
          (ConcreteCategory.bijective_of_isIso ((πi i j).stalkMap x)).1
        exact hqqstalk i _ (hpiinj hab)
      intro a b hab
      have hbijι : Function.Bijective (Ov.ι.stalkMap (qij.base x)).hom :=
        ConcreteCategory.bijective_of_isIso _
      obtain ⟨a', ha'⟩ := hbijι.2 a
      obtain ⟨b', hb'⟩ := hbijι.2 b
      have hcompinj2 : Function.Injective ((qij ≫ Ov.ι).stalkMap x) := by
        have hcong := Scheme.Hom.stalkMap_congr_hom (qij ≫ Ov.ι) (πi i j ≫ qq i) hfac1 x
        intro u v huv
        have h1 : (qij ≫ Ov.ι).stalkMap x u =
            ((πi i j ≫ qq i).stalkMap x)
              (((U i).presheaf.stalkCongr (Inseparable.of_eq
                (congrArg (fun m : P i j ⟶ U i => m.base x) hfac1))).hom u) := by
          simpa only [CommRingCat.comp_apply] using congrArg (fun m => m u) hcong
        have h2 : (qij ≫ Ov.ι).stalkMap x v =
            ((πi i j ≫ qq i).stalkMap x)
              (((U i).presheaf.stalkCongr (Inseparable.of_eq
                (congrArg (fun m : P i j ⟶ U i => m.base x) hfac1))).hom v) := by
          simpa only [CommRingCat.comp_apply] using congrArg (fun m => m v) hcong
        have heq := hcompinj (h1.symm.trans (huv.trans h2))
        exact (ConcreteCategory.bijective_of_isIso _).1 heq
      have hkey : a' = b' := by
        apply hcompinj2
        rw [Scheme.Hom.stalkMap_comp]
        change (qij.stalkMap x) (Ov.ι.stalkMap (qij.base x) a') =
          (qij.stalkMap x) (Ov.ι.stalkMap (qij.base x) b')
        rw [ha', hb', hab]
      rw [← ha', ← hb', hkey]
    obtain ⟨gij, hgopen, hgfac⟩ :=
      glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSecondImmersion
        X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w
        hwinit qq hqq hW
        (fun k => by
          obtain ⟨R, G, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
            Rrep, ε, h15, h16, -, h17⟩ := hC1 k
          exact ⟨R, G, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
            Rrep, ε, h15, h16, h17⟩)
        P πi πj hfac huniv hatlas i j Ov.toScheme Ov.ι qij inferInstance
        hqsurj hqstalk hfac1 (fun x y hxy => (hsat2 i j).2 x y hxy)
    exact ⟨Ov.toScheme, Ov.ι, gij, qij, inferInstance, hgopen, hqsurj, hqstalk, hfac1, hgfac⟩
  choose V f g q h using hpair
  refine ⟨V, f, g, q, fun i j => ⟨(h i j).1, (h i j).2.1⟩,
    fun i j => ⟨(h i j).2.2.1, (h i j).2.2.2.1, (h i j).2.2.2.2.1, (h i j).2.2.2.2.2⟩⟩

end HodgeAtoms.Stack
