module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import Hironaka.Scheme.Smooth.Origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.KrullDimension.Fiber
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The reduced support stalks of a pointed étale refinement represent the actual
pullbacks of the rational function and admit compatible fractions. -/
@[blueprint "chow_chart_refinement_fractions"]
theorem ordAtlas_refinement_fractions {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (ξ : StackPoints X) (f : (functionField X ξ)ˣ)
    {U W : Scheme.{u}} [IsLocallyNoetherian U] [IsLocallyNoetherian W]
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (a : W ⟶ U) (ha : Etale a) (w : W)
    (r : StackInGroupoids.Hom (schemeStack W) X)
    (hr : Nonempty (Pseudofunctor.StrongTrans.Modification r ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp p))) :
    let VA := reducedClosedSubscheme (ordAtlasSupport ξ p)
    let iA : VA ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ p)
    let VB := reducedClosedSubscheme (ordAtlasSupport ξ r)
    let iB : VB ⟶ W := reducedClosedSubschemeι (ordAtlasSupport ξ r)
    (ordAtlas r w (f : functionField X ξ) = 0 ∧
      ordAtlas p (a w) (f : functionField X ξ) = 0) ∨
    ∃ (b : VB ⟶ VA) (_ : IsPullback b iB iA a) (zB : VB),
      iB zB = w ∧ Order.coheight (b zB) = 1 ∧ Order.coheight zB = 1 ∧
      let A := VA.presheaf.stalk (b zB)
      let B := VB.presheaf.stalk zB
      let φ : A →+* B := (b.stalkMap zB).hom
      letI := φ.toAlgebra
      _root_.IsReduced A ∧ _root_.IsReduced B ∧ IsNoetherianRing A ∧ IsNoetherianRing B ∧
        Ring.KrullDimLE 1 A ∧ Ring.KrullDimLE 1 B ∧
        IsLocalHom φ ∧ Module.Flat A B ∧
        (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B ∧
        ∃ (c d : nonZeroDivisors A) (c' d' : nonZeroDivisors B),
          ordAtlasRepresents p (f : functionField X ξ) (b zB) (c, d) ∧
          ordAtlasRepresents r (f : functionField X ξ) zB (c', d') ∧
          ordAtlas p (a w) (f : functionField X ξ) = branchOrder A c d ∧
          ordAtlas r w (f : functionField X ξ) = branchOrder B c' d' ∧
          (∃ hφnz : (nonZeroDivisors A) ≤ (nonZeroDivisors B).comap φ,
            IsLocalization.map (Localization (nonZeroDivisors B)) φ hφnz
              (Localization.mk c.val d) = Localization.mk c'.val d') ∧
          φ c.val * d'.val = c'.val * φ d.val := by
  let VA := reducedClosedSubscheme (ordAtlasSupport ξ p)
  let iA : VA ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ p)
  let VB := reducedClosedSubscheme (ordAtlasSupport ξ r)
  let iB : VB ⟶ W := reducedClosedSubschemeι (ordAtlasSupport ξ r)
  by_cases hzero : ordAtlas r w (f : functionField X ξ) = 0 ∧
      ordAtlas p (a w) (f : functionField X ξ) = 0
  · exact Or.inl hzero
  · right
    obtain ⟨m⟩ := hr
    have hq_nat : ∀ {U' T' T'' : Scheme.{u}}
        (q : StackInGroupoids.Hom (schemeStack U') X) (g : T' ⟶ T'') (h : T'' ⟶ U'),
        Nonempty ((q.app (.mk (Opposite.op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ U')) from ⟨⟨g ≫ h⟩⟩) ≅
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((q.app (.mk (Opposite.op T''))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T'' ⟶ U')) from ⟨⟨h⟩⟩))) := by
      intro U' T' T'' q g h
      let f_hom := ((q.naturality g.op.toLoc).hom.toNatTrans).app
        (show ULift.{u + 1} (Discrete (T'' ⟶ U')) from ⟨⟨h⟩⟩)
      have hf_iso : IsIso f_hom := (X.isGroupoid T').all_isIso f_hom
      exact ⟨@asIso _ _ _ _ f_hom hf_iso⟩
    have hmod_iso : ∀ {T : Scheme.{u}} (g : T ⟶ W),
        Nonempty ((r.app (.mk (Opposite.op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ W)) from ⟨⟨g⟩⟩) ≅
          (p.app (.mk (Opposite.op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨g ≫ a⟩⟩)) := by
      intro T g
      let f_hom := (m.app (.mk (Opposite.op T))).toNatTrans.app
        (show ULift.{u + 1} (Discrete (T ⟶ W)) from ⟨⟨g⟩⟩)
      have hf_iso : IsIso f_hom := (X.isGroupoid T).all_isIso f_hom
      exact ⟨@asIso _ _ _ _ f_hom hf_iso⟩
    have hpts : ∀ x : W, StackPoints.ofScheme r x = StackPoints.ofScheme p (a x) := by
      intro x
      simp only [StackPoints.ofScheme_eq_ofObj]
      apply Quot.sound
      let L : Scheme.{u} := Spec (W.residueField x)
      have hL : IsSpecOfField L := ⟨W.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let j : L ⟶ Spec (U.residueField (a x)) := Spec.map (a.residueFieldMap x)
      refine ⟨L, hL, 𝟙 L, j, ?_⟩
      let gW : L ⟶ W := W.fromSpecResidueField x
      let gU : Spec (U.residueField (a x)) ⟶ U := U.fromSpecResidueField (a x)
      have hj : j ≫ gU = gW ≫ a := a.SpecMap_residueFieldMap_fromSpecResidueField x
      obtain ⟨e1⟩ := hq_nat r gW (𝟙 W)
      obtain ⟨e2⟩ := hmod_iso gW
      obtain ⟨e3⟩ := hq_nat p j gU
      obtain ⟨e4⟩ := hq_nat p gU (𝟙 U)
      let f_id := (X.toSchPseudofunctor.mapId (.mk (Opposite.op L))).hom.toNatTrans.app
        ((X.toSchPseudofunctor.map gW.op.toLoc).toFunctor.obj
          ((r.app (.mk (Opposite.op W))).toFunctor.obj ⟨⟨𝟙 W⟩⟩))
      have hf_id : IsIso f_id := (X.isGroupoid L).all_isIso f_id
      have e_id : (X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          ((X.toSchPseudofunctor.map gW.op.toLoc).toFunctor.obj
            ((r.app (.mk (Opposite.op W))).toFunctor.obj ⟨⟨𝟙 W⟩⟩)) ≅
          (X.toSchPseudofunctor.map gW.op.toLoc).toFunctor.obj
            ((r.app (.mk (Opposite.op W))).toFunctor.obj ⟨⟨𝟙 W⟩⟩) :=
        @asIso _ _ _ _ f_id hf_id
      have e1' : (X.toSchPseudofunctor.map gW.op.toLoc).toFunctor.obj
          ((r.app (.mk (Opposite.op W))).toFunctor.obj ⟨⟨𝟙 W⟩⟩) ≅
          (r.app (.mk (Opposite.op L))).toFunctor.obj ⟨⟨gW⟩⟩ := by
        simpa [Category.comp_id] using e1.symm
      have e23 : (p.app (.mk (Opposite.op L))).toFunctor.obj ⟨⟨gW ≫ a⟩⟩ ≅
          (p.app (.mk (Opposite.op L))).toFunctor.obj ⟨⟨j ≫ gU⟩⟩ :=
        eqToIso (by rw [hj])
      have e4' : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((p.app (.mk (Opposite.op (Spec (U.residueField (a x)))))).toFunctor.obj ⟨⟨gU⟩⟩) ≅
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            ((X.toSchPseudofunctor.map gU.op.toLoc).toFunctor.obj
              ((p.app (.mk (Opposite.op U))).toFunctor.obj ⟨⟨𝟙 U⟩⟩)) :=
        (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
          (by simpa [Category.comp_id] using e4)
      exact ⟨e_id ≪≫ e1' ≪≫ e2 ≪≫ e23 ≪≫ e3 ≪≫ e4'⟩
    have hsupp_eq : (ordAtlasSupport ξ r : Set W) = a ⁻¹' (ordAtlasSupport ξ p : Set U) := by
      ext x
      simp [ordAtlasSupport, hpts]
    have hsupport : ∃ b : VB ⟶ VA, IsPullback b iB iA a := by
      let P := Limits.pullback iA a
      let fst : P ⟶ VA := Limits.pullback.fst iA a
      let snd : P ⟶ W := Limits.pullback.snd iA a
      have hpb : IsPullback fst snd iA a := IsPullback.of_hasPullback iA a
      have hfst_etale : Etale fst := MorphismProperty.of_isPullback hpb.flip ha
      have hfst_smooth : Smooth fst := inferInstance
      have hP_red : AlgebraicGeometry.IsReduced P := isReduced_of_smooth fst
      have hsnd_closed : IsClosedImmersion snd :=
        MorphismProperty.of_isPullback hpb (reducedClosedSubschemeι_isClosedImmersion _)
      have hrange_snd : Set.range snd = (ordAtlasSupport ξ r : Set W) := by
        ext x
        rw [hsupp_eq, Set.mem_preimage, ← range_reducedClosedSubschemeι (ordAtlasSupport ξ p)]
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨fst z, by
            have := congrArg (fun g : P ⟶ U => g z) hpb.w
            simpa [iA, fst, snd] using this⟩
        · rintro ⟨v, hv⟩
          obtain ⟨z, -, hzx⟩ := Scheme.Pullback.exists_preimage_pullback v x hv
          exact ⟨z, hzx⟩
      have hker_snd : snd.ker = Scheme.IdealSheafData.vanishingIdeal (ordAtlasSupport ξ r) := by
        have h := Scheme.IdealSheafData.map_vanishingIdeal snd (⊤ : TopologicalSpace.Closeds P)
        rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
          Scheme.IdealSheafData.map_bot] at h
        have himg : snd '' ((⊤ : TopologicalSpace.Closeds P) : Set P) =
            (ordAtlasSupport ξ r : Set W) := by
          simpa only [TopologicalSpace.Closeds.coe_top, Set.image_univ] using hrange_snd
        have hcl : TopologicalSpace.Closeds.closure (ordAtlasSupport ξ r : Set W) =
            ordAtlasSupport ξ r :=
          TopologicalSpace.Closeds.ext (ordAtlasSupport ξ r).2.closure_eq
        rw [himg, hcl] at h
        exact h
      have hker_iB : iB.ker = Scheme.IdealSheafData.vanishingIdeal (ordAtlasSupport ξ r) :=
        Scheme.IdealSheafData.ker_subschemeι _
      let toP : VB ⟶ P := IsClosedImmersion.lift snd iB (hker_snd.trans hker_iB.symm).le
      let fromP : P ⟶ VB := IsClosedImmersion.lift iB snd (hker_iB.trans hker_snd.symm).le
      have hto_fac : toP ≫ snd = iB := IsClosedImmersion.lift_fac snd iB _
      have hfrom_fac : fromP ≫ iB = snd := IsClosedImmersion.lift_fac iB snd _
      let he_iso : VB ≅ P :=
        { hom := toP
          inv := fromP
          hom_inv_id := by
            rw [← cancel_mono iB, Category.assoc, hfrom_fac, hto_fac, Category.id_comp]
          inv_hom_id := by
            rw [← cancel_mono snd, Category.assoc, hto_fac, hfrom_fac, Category.id_comp] }
      refine ⟨toP ≫ fst, ?_⟩
      refine IsPullback.of_iso hpb he_iso.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        (by simp) (by simp)
      · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
        change fst = fromP ≫ toP ≫ fst
        rw [← Category.assoc, he_iso.inv_hom_id, Category.id_comp]
      · simp [he_iso, hfrom_fac]
    obtain ⟨b, hb⟩ := hsupport
    have hb_etale : Etale b := MorphismProperty.of_isPullback hb.flip ha
    have hlocNoethVA : IsLocallyNoetherian VA := LocallyOfFiniteType.isLocallyNoetherian iA
    have hlocNoethVB : IsLocallyNoetherian VB := LocallyOfFiniteType.isLocallyNoetherian iB
    have hco_eq : ∀ z : VB, Order.coheight (b z) = Order.coheight z := by
      intro z
      let : Algebra (VA.presheaf.stalk (b z)) (VB.presheaf.stalk z) := (b.stalkMap z).hom.toAlgebra
      have hflat_z : Module.Flat (VA.presheaf.stalk (b z)) (VB.presheaf.stalk z) :=
        Flat.stalkMap b z
      have hgd : Algebra.HasGoingDown (VA.presheaf.stalk (b z)) (VB.presheaf.stalk z) :=
        Algebra.HasGoingDown.of_flat
      have hmax_z : (IsLocalRing.maximalIdeal (VA.presheaf.stalk (b z))).map
          (algebraMap (VA.presheaf.stalk (b z)) (VB.presheaf.stalk z)) =
          IsLocalRing.maximalIdeal (VB.presheaf.stalk z) :=
        AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale b z
      have hdim_eq : ringKrullDim (VB.presheaf.stalk z) =
          ringKrullDim (VA.presheaf.stalk (b z)) :=
        TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq hmax_z
      rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at hdim_eq
      exact (WithBot.coe_inj.mp hdim_eq).symm
    have hzB_ex : ∃ zB : VB, iB zB = w ∧ Order.coheight (b zB) = 1 ∧ Order.coheight zB = 1 := by
      by_cases h1 : ordAtlas r w (f : functionField X ξ) ≠ 0
      · have hex : ∃ zB : VB, iB zB = w ∧ Order.coheight zB = 1 := by
          by_contra hne
          apply h1
          exact ordAtlas_eq_zero_of_not_exists_lift r w (f : functionField X ξ) hne
        obtain ⟨zB, hzw, hcoB⟩ := hex
        exact ⟨zB, hzw, (hco_eq zB).trans hcoB, hcoB⟩
      · push Not at h1
        have h2 : ordAtlas p (a w) (f : functionField X ξ) ≠ 0 := fun h2 => hzero ⟨h1, h2⟩
        have hex : ∃ zA : VA, iA zA = a w ∧ Order.coheight zA = 1 := by
          by_contra hne
          apply h2
          exact ordAtlas_eq_zero_of_not_exists_lift p (a w) (f : functionField X ξ) hne
        obtain ⟨zA, hza, hcoA⟩ := hex
        have hw_mem : w ∈ Set.range iB := by
          rw [range_reducedClosedSubschemeι, hsupp_eq, Set.mem_preimage,
            ← range_reducedClosedSubschemeι]
          exact ⟨zA, hza⟩
        obtain ⟨zB, hzw⟩ := hw_mem
        have hbz : b zB = zA := by
          apply iA.isClosedEmbedding.injective
          have := congrArg (fun g : VB ⟶ U => g zB) hb.w
          simpa [iA, iB, hzw, hza] using this
        have hcoA' : Order.coheight (b zB) = 1 := hbz ▸ hcoA
        exact ⟨zB, hzw, hcoA', (hco_eq zB).symm.trans hcoA'⟩
    obtain ⟨zB, hzw, hcoA, hcoB⟩ := hzB_ex
    refine ⟨b, hb, zB, hzw, hcoA, hcoB, ?_⟩
    let A := VA.presheaf.stalk (b zB)
    let B := VB.presheaf.stalk zB
    let φ : A →+* B := (b.stalkMap zB).hom
    let : Algebra A B := φ.toAlgebra
    have hredA : _root_.IsReduced A := inferInstance
    have hredB : _root_.IsReduced B := inferInstance
    have hnoethA : IsNoetherianRing A := inferInstance
    have hnoethB : IsNoetherianRing B := inferInstance
    have hdimA : Ring.KrullDimLE 1 A := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hcoA]; rfl
    have hdimB : Ring.KrullDimLE 1 B := by
      rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hcoB]; rfl
    have hlocal : IsLocalHom φ := inferInstance
    have hflat : Module.Flat A B := Flat.stalkMap b zB
    have hmax : (IsLocalRing.maximalIdeal A).map φ = IsLocalRing.maximalIdeal B :=
      AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale b zB
    have hφnz : (nonZeroDivisors A) ≤ (nonZeroDivisors B).comap φ :=
      fun _ hx => Module.Flat.algebraMap_mem_nonZeroDivisors hx
    have hgen_comp : ∀ (V : Scheme.{u}) (y : V),
        cycleComponentι V y (genericPoint (cycleComponent V y)) = y := by
      intro V y
      have hy_mem : y ∈ Set.range (cycleComponentι V y) := by
        rw [range_cycleComponentι]
        exact subset_closure rfl
      obtain ⟨g, hg⟩ := hy_mem
      have h1 : cycleComponentι V y (genericPoint (cycleComponent V y)) ⤳ y := by
        have h1' := ((genericPoint_spec (cycleComponent V y)).specializes (y := g) trivial).map
          (cycleComponentι V y).continuous
        rwa [hg] at h1'
      have h2 : y ⤳ cycleComponentι V y (genericPoint (cycleComponent V y)) := by
        rw [specializes_iff_mem_closure, ← range_cycleComponentι]
        exact ⟨genericPoint (cycleComponent V y), rfl⟩
      exact (h1.antisymm h2).eq
    have hcond_gen : ∀ {U' : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack U') X)
        (y : reducedClosedSubscheme (ordAtlasSupport ξ q)),
        StackPoints.ofScheme q (reducedClosedSubschemeι (ordAtlasSupport ξ q) y) = ξ →
        let C := cycleComponent (reducedClosedSubscheme (ordAtlasSupport ξ q)) y
        let K := C.functionField
        let t := (q.app (.mk (Opposite.op (Spec K)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec K ⟶ U')) from
            ⟨⟨C.fromSpecStalk (genericPoint C) ≫
              cycleComponentι (reducedClosedSubscheme (ordAtlasSupport ξ q)) y ≫
              reducedClosedSubschemeι (ordAtlasSupport ξ q)⟩⟩)
        AlgebraicGeometry.IsReduced (Spec K) ∧ ∀ x : Spec K, StackPoints.ofObj t x = ξ := by
      intro U' q y hyξ
      dsimp only
      let V' := reducedClosedSubscheme (ordAtlasSupport ξ q)
      let i' : V' ⟶ U' := reducedClosedSubschemeι (ordAtlasSupport ξ q)
      let C := cycleComponent V' y
      let K := C.functionField
      let cK : Spec K ⟶ U' := C.fromSpecStalk (genericPoint C) ≫ cycleComponentι V' y ≫ i'
      have hredK : AlgebraicGeometry.IsReduced (Spec K) := by
        rw [affine_isReduced_iff]
        infer_instance
      refine ⟨hredK, ?_⟩
      intro x
      have hx_img : C.fromSpecStalk (genericPoint C) x = genericPoint C := by
        have h1 : C.fromSpecStalk (genericPoint C) x ⤳ genericPoint C := by
          have hx_mem : C.fromSpecStalk (genericPoint C) x ∈
              Set.range (C.fromSpecStalk (genericPoint C)) := ⟨x, rfl⟩
          rw [Scheme.range_fromSpecStalk] at hx_mem
          exact hx_mem
        have h2 : genericPoint C ⤳ C.fromSpecStalk (genericPoint C) x :=
          (genericPoint_spec C).specializes trivial
        exact (h1.antisymm h2).eq
      have hcKx : cK x = i' y := by
        change i' (cycleComponentι V' y (C.fromSpecStalk (genericPoint C) x)) = i' y
        rw [hx_img, hgen_comp V' y]
      have hobj_eq : StackPoints.ofObj
          ((q.app (.mk (Opposite.op (Spec K)))).toFunctor.obj ⟨⟨cK⟩⟩) x =
          StackPoints.ofScheme q (cK x) := by
        rw [StackPoints.ofScheme_eq_ofObj]
        apply Quot.sound
        let L : Scheme.{u} := Spec ((Spec K).residueField x)
        have hL : IsSpecOfField L :=
          ⟨(Spec K).residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let j : L ⟶ Spec (U'.residueField (cK x)) := Spec.map (cK.residueFieldMap x)
        refine ⟨L, hL, 𝟙 L, j, ?_⟩
        let gK : L ⟶ Spec K := (Spec K).fromSpecResidueField x
        let gU : Spec (U'.residueField (cK x)) ⟶ U' := U'.fromSpecResidueField (cK x)
        have hj : j ≫ gU = gK ≫ cK := cK.SpecMap_residueFieldMap_fromSpecResidueField x
        obtain ⟨e1⟩ := hq_nat q gK cK
        obtain ⟨e3⟩ := hq_nat q j gU
        obtain ⟨e4⟩ := hq_nat q gU (𝟙 U')
        let f_id := (X.toSchPseudofunctor.mapId (.mk (Opposite.op L))).hom.toNatTrans.app
          ((X.toSchPseudofunctor.map gK.op.toLoc).toFunctor.obj
            ((q.app (.mk (Opposite.op (Spec K)))).toFunctor.obj ⟨⟨cK⟩⟩))
        have hf_id : IsIso f_id := (X.isGroupoid L).all_isIso f_id
        have e_id : (X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
            ((X.toSchPseudofunctor.map gK.op.toLoc).toFunctor.obj
              ((q.app (.mk (Opposite.op (Spec K)))).toFunctor.obj ⟨⟨cK⟩⟩)) ≅
            (X.toSchPseudofunctor.map gK.op.toLoc).toFunctor.obj
              ((q.app (.mk (Opposite.op (Spec K)))).toFunctor.obj ⟨⟨cK⟩⟩) :=
          @asIso _ _ _ _ f_id hf_id
        have e23 : (q.app (.mk (Opposite.op L))).toFunctor.obj ⟨⟨gK ≫ cK⟩⟩ ≅
            (q.app (.mk (Opposite.op L))).toFunctor.obj ⟨⟨j ≫ gU⟩⟩ :=
          eqToIso (by rw [hj])
        have e4' : (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
            ((q.app (.mk (Opposite.op (Spec (U'.residueField (cK x)))))).toFunctor.obj ⟨⟨gU⟩⟩) ≅
            (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
              ((X.toSchPseudofunctor.map gU.op.toLoc).toFunctor.obj
                ((q.app (.mk (Opposite.op U'))).toFunctor.obj ⟨⟨𝟙 U'⟩⟩)) :=
          (X.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
            (by simpa [Category.comp_id] using e4)
        exact ⟨e_id ≪≫ e1.symm ≪≫ e23 ≪≫ e3 ≪≫ e4'⟩
      rw [hobj_eq, hcKx]
      exact hyξ
    obtain ⟨c, d, hrepA⟩ := ordAtlas_fraction_exists ξ f p (b zB)
    let c' : nonZeroDivisors B := ⟨φ c.val, hφnz c.property⟩
    let d' : nonZeroDivisors B := ⟨φ d.val, hφnz d.property⟩
    have hrepB : ordAtlasRepresents r (f : functionField X ξ) zB (c', d') := by
      classical
      intro yB wB hyB
      dsimp only
      intro hB
      let yA : VA := b yB
      have hyA : closure {yA} ∈ irreducibleComponents VA := by
        refine ⟨isIrreducible_singleton.closure, ?_⟩
        intro K hK hsub
        obtain ⟨η, hη⟩ := QuasiSober.sober hK.closure isClosed_closure
        have hηyA : η ⤳ yA := by
          rw [specializes_iff_mem_closure, hη]
          exact subset_closure (hsub (subset_closure rfl))
        have hgen : GeneralizingMap b := Flat.generalizingMap b
        obtain ⟨ηB, hηB, hbηB⟩ := hgen hηyA
        have hcl_sub : closure {yB} ⊆ closure {ηB} :=
          closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hηB))
            isClosed_closure
        have hcl_eq : closure {ηB} = closure {yB} :=
          le_antisymm (hyB.2 isIrreducible_singleton.closure hcl_sub) hcl_sub
        have hηB_eq : ηB = yB := by
          have h1 : yB ⤳ ηB := by
            rw [specializes_iff_mem_closure, ← hcl_eq]
            exact subset_closure rfl
          exact (hηB.antisymm h1).eq
        have hη_eq : η = yA := hbηB.symm.trans (congrArg b hηB_eq)
        rw [← hη_eq, hη]
        exact subset_closure
      let CB := cycleComponent VB yB
      let CA := cycleComponent VA yA
      let KB := CB.functionField
      let KA := CA.functionField
      have hker_le : (cycleComponentι VA yA).ker ≤ (cycleComponentι VB yB ≫ b).ker := by
        have hmap := Scheme.IdealSheafData.map_vanishingIdeal (cycleComponentι VB yB ≫ b)
          (⊤ : TopologicalSpace.Closeds CB)
        rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
          Scheme.IdealSheafData.map_bot] at hmap
        rw [hmap]
        change (Scheme.IdealSheafData.vanishingIdeal
            (X := VA) ⟨closure {yA}, isClosed_closure⟩).subschemeι.ker ≤ _
        rw [Scheme.IdealSheafData.ker_subschemeι]
        apply Scheme.IdealSheafData.vanishingIdeal_antimono
        change closure ((cycleComponentι VB yB ≫ b) '' Set.univ) ⊆ closure {yA}
        refine closure_minimal ?_ isClosed_closure
        have himg : (cycleComponentι VB yB ≫ b) '' Set.univ = b '' closure {yB} := by
          have h1 : Set.range (cycleComponentι VB yB ≫ b) =
              b '' Set.range (cycleComponentι VB yB) := by simp [Set.range_comp]
          rwa [Set.image_univ, h1, range_cycleComponentι]
        rw [himg]
        refine (image_closure_subset_closure_image b.continuous).trans ?_
        simp [yA]
      let bC : CB ⟶ CA := IsClosedImmersion.lift (cycleComponentι VA yA)
        (cycleComponentι VB yB ≫ b) hker_le
      have hbC_fac : bC ≫ cycleComponentι VA yA = cycleComponentι VB yB ≫ b :=
        IsClosedImmersion.lift_fac _ _ _
      let wA : CA := bC wB
      have hA : cycleComponentι VA yA wA = b zB := by
        have h2 := congrArg (fun g : CB ⟶ VA => g wB) hbC_fac
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hB] at h2
        exact h2
      have hbC_gen : bC (genericPoint CB) = genericPoint CA := by
        apply (cycleComponentι VA yA).isClosedEmbedding.injective
        have h2 := congrArg (fun g : CB ⟶ VA => g (genericPoint CB)) hbC_fac
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h2
        have h3B : cycleComponentι VB yB (genericPoint CB) = yB := hgen_comp VB yB
        have h3A : cycleComponentι VA yA (genericPoint CA) = yA := hgen_comp VA yA
        rw [h3B] at h2
        exact h2.trans h3A.symm
      have hbC_dom : IsDominant bC := by
        constructor
        rw [denseRange_iff_closure_range]
        refine Set.eq_univ_of_subset (closure_mono (Set.singleton_subset_iff.mpr
          ⟨genericPoint CB, hbC_gen⟩)) ?_
        exact genericPoint_closure CA
      have hrepA_y := hrepA yA wA hyA hA
      dsimp only [RingHom.coe_comp, Function.comp_apply] at hrepA_y
      have hstalk_eq : ∀ x : A,
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap bC).hom (algebraMap (CA.presheaf.stalk wA) KA
            (((cycleComponentι VA yA).stalkMap wA).hom (hA.symm ▸ x))) =
          algebraMap (CB.presheaf.stalk wB) KB
            (((cycleComponentι VB yB).stalkMap wB).hom (hB.symm ▸ φ x)) := by
        intro x
        rw [bC.functionFieldMap_algebraMap_stalk wB]
        congr 1
        have hcomp1 : (bC.stalkMap wB).hom
            (((cycleComponentι VA yA).stalkMap wA).hom (hA.symm ▸ x)) =
            ((bC ≫ cycleComponentι VA yA).stalkMap wB).hom (hA.symm ▸ x) := by
          rw [Scheme.Hom.stalkMap_comp]
          rfl
        rw [hcomp1]
        have hEq : ∀ {f₁ f₂ : CB ⟶ VA} (hf : f₁ = f₂) {z' : VA}
            (h1 : f₁ wB = z') (h2 : f₂ wB = z') (s : VA.presheaf.stalk z'),
            (f₁.stalkMap wB).hom (h1.symm ▸ s) = (f₂.stalkMap wB).hom (h2.symm ▸ s) := by
          rintro f _ rfl _ rfl _ s
          rfl
        have h2 : (cycleComponentι VB yB ≫ b) wB = b zB := by
          change b (cycleComponentι VB yB wB) = b zB
          rw [hB]
        have hcomp2 : ∀ {z' : VB} (hz' : cycleComponentι VB yB wB = z')
            (s : VA.presheaf.stalk (b z')),
            ((cycleComponentι VB yB ≫ b).stalkMap wB).hom
              ((congrArg b hz').symm ▸ s) =
            ((cycleComponentι VB yB).stalkMap wB).hom (hz'.symm ▸ (b.stalkMap z').hom s) := by
          rintro _ rfl s
          rw [Scheme.Hom.stalkMap_comp]
          rfl
        exact (hEq hbC_fac hA h2 x).trans (hcomp2 hB x)
      have hv_eq :
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap bC).hom
            (if StackPoints.ofScheme p (iA yA) = ξ then
              if h : AlgebraicGeometry.IsReduced (Spec KA) ∧ ∀ x : Spec KA,
                  StackPoints.ofObj ((p.app (.mk (Opposite.op (Spec KA)))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (Spec KA ⟶ U)) from
                      ⟨⟨CA.fromSpecStalk (genericPoint CA) ≫ cycleComponentι VA yA ≫ iA⟩⟩)) x = ξ then
                (Scheme.ΓSpecIso KA).hom ((f : functionField X ξ).1 ⟨⟨Spec KA, _⟩, h⟩)
              else 0
            else 1) =
          (if StackPoints.ofScheme r (iB yB) = ξ then
            if h : AlgebraicGeometry.IsReduced (Spec KB) ∧ ∀ x : Spec KB,
                StackPoints.ofObj ((r.app (.mk (Opposite.op (Spec KB)))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (Spec KB ⟶ W)) from
                    ⟨⟨CB.fromSpecStalk (genericPoint CB) ≫ cycleComponentι VB yB ≫ iB⟩⟩)) x = ξ then
              (Scheme.ΓSpecIso KB).hom ((f : functionField X ξ).1 ⟨⟨Spec KB, _⟩, h⟩)
            else 0
          else 1) := by
        have hpt_eq : StackPoints.ofScheme r (iB yB) = StackPoints.ofScheme p (iA yA) := by
          rw [hpts (iB yB)]
          congr 1
          have := congrArg (fun g : VB ⟶ U => g yB) hb.w
          simpa [iA, iB, yA] using this.symm
        rw [hpt_eq]
        by_cases hξ : StackPoints.ofScheme p (iA yA) = ξ
        · rw [if_pos hξ, if_pos hξ]
          have hcondA := hcond_gen p yA hξ
          have hcondB := hcond_gen r yB (hpt_eq.trans hξ)
          rw [dite_eq_left hcondA, dite_eq_left hcondB]
          let g_spec : Spec KB ⟶ Spec KA := Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap bC)
          let cA : Spec KA ⟶ U := CA.fromSpecStalk (genericPoint CA) ≫ cycleComponentι VA yA ≫ iA
          let cB : Spec KB ⟶ W := CB.fromSpecStalk (genericPoint CB) ≫ cycleComponentι VB yB ≫ iB
          have hg_fac : g_spec ≫ cA = cB ≫ a := by
            dsimp only [g_spec, cA, cB]
            rw [bC.SpecMap_functionFieldMap_fromSpecStalk_assoc,
              reassoc_of% hbC_fac, Category.assoc, Category.assoc, hb.w]
          obtain ⟨e1⟩ := hmod_iso cB
          obtain ⟨e2⟩ := hq_nat p g_spec cA
          have e12 : (p.app (.mk (Opposite.op (Spec KB)))).toFunctor.obj ⟨⟨cB ≫ a⟩⟩ ≅
              (p.app (.mk (Opposite.op (Spec KB)))).toFunctor.obj ⟨⟨g_spec ≫ cA⟩⟩ :=
            eqToIso (by rw [hg_fac])
          have hf_pull := (f : functionField X ξ).2 ⟨⟨Spec KA, _⟩, hcondA⟩
            ⟨⟨Spec KB, _⟩, hcondB⟩ g_spec ⟨e1 ≪≫ e12 ≪≫ e2⟩
          have hnat := congrArg (fun k : Γ(Spec KA, ⊤) ⟶ KB => k.hom ((f : functionField X ξ).1
            ⟨⟨Spec KA, _⟩, hcondA⟩)) (Scheme.ΓSpecIso_naturality (AlgebraicGeometry.Scheme.Hom.functionFieldMap bC))
          dsimp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
          rw [← hnat, ← hf_pull]
        · rw [if_neg hξ, if_neg hξ, map_one]
      have happ := congrArg (AlgebraicGeometry.Scheme.Hom.functionFieldMap bC).hom hrepA_y
      rw [map_mul, hstalk_eq c.val, hstalk_eq d.val, hv_eq] at happ
      exact happ
    have hordA : ordAtlas p (a w) (f : functionField X ξ) = branchOrder A c d := by
      have haw : iA (b zB) = a w := by
        have := congrArg (fun g : VB ⟶ U => g zB) hb.w
        simpa [iA, iB, hzw] using this
      exact ordAtlas_eq_branchOrder p (a w) (f : functionField X ξ) (b zB) haw hcoA (c, d) hrepA
    have hordB : ordAtlas r w (f : functionField X ξ) = branchOrder B c' d' :=
      ordAtlas_eq_branchOrder r w (f : functionField X ξ) zB hzw hcoB (c', d') hrepB
    refine ⟨hredA, hredB, hnoethA, hnoethB, hdimA, hdimB, hlocal, hflat, hmax,
      c, d, c', d', hrepA, hrepB, hordA, hordB, ⟨hφnz, ?_⟩, rfl⟩
    rw [Localization.mk_eq_mk', Localization.mk_eq_mk']
    exact IsLocalization.map_mk' (Q := Localization (nonZeroDivisors B)) hφnz c.val d

end HodgeAtoms.Stack
