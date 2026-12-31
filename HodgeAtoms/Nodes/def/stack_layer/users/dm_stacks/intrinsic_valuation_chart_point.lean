module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_points_open
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.Topology.NoetherianSpace

/-!
# Generic points of divisor charts have the same image in the stack

Step of `intrinsic_valuation_chart_independent`: for two étale charts of the source `S` of a
normalization datum, with divisor charts `Zᵢ ≃ D ×_S h_Uᵢ` and points `zᵢ` generic in irreducible
components of `Zᵢ`, the points `j₁(z₁)` and `j₂(z₂)` have the same image in `|S|` (the generic
point of `D`).
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `N` be a normalization datum of an integral closed substack `W` of `X` with source `S`,
and `D` an integral closed substack of `S`. For representable étale morphisms `p₁ : h_U₁ ⟶ S` and
`p₂ : h_U₂ ⟶ S`, closed immersions `jᵢ : Zᵢ ⟶ Uᵢ` with equivalences `eᵢ : h_Zᵢ ≃ D ×_S h_Uᵢ` whose
second projection sends `eᵢ(φ)` to `jᵢ ∘ φ`, and points `zᵢ` generic in irreducible components of
`Zᵢ`, the points `j₁(z₁)` of `U₁` and `j₂(z₂)` of `U₂` have the same image in `|S|`. -/
@[blueprint "def.stack_layer.users.dm_stacks.intrinsic_valuation_chart_point"]
theorem chartDivisorGenericPoint_eq {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W)
    (D : IntegralClosedSubstack N.source) :
    ∀ (U₁ : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack U₁) N.source.X)
      (_hEt₁ : IsRepresentableWith (HoldsViaSome @Etale) p₁)
      (Z₁ : Scheme.{u}) (j₁ : Z₁ ⟶ U₁) (_hClosed₁ : AlgebraicGeometry.IsClosedImmersion j₁)
      (e₁ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z₁).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source D.W).left p₁))
      (_hCompat₁ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z₁).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source D.W).left p₁).app T).toFunctor.obj
              ((e₁.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j₁)
      (z₁ : Z₁) (_hGeneric₁ : ∃ C ∈ irreducibleComponents Z₁, IsGenericPoint z₁ C)
      (U₂ : Scheme.{u}) (p₂ : StackInGroupoids.Hom (schemeStack U₂) N.source.X)
      (_hEt₂ : IsRepresentableWith (HoldsViaSome @Etale) p₂)
      (Z₂ : Scheme.{u}) (j₂ : Z₂ ⟶ U₂) (_hClosed₂ : AlgebraicGeometry.IsClosedImmersion j₂)
      (e₂ : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z₂).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source D.W).left p₂))
      (_hCompat₂ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z₂).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source D.W).left p₂).app T).toFunctor.obj
              ((e₂.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j₂)
      (z₂ : Z₂) (_hGeneric₂ : ∃ C ∈ irreducibleComponents Z₂, IsGenericPoint z₂ C),
      StackPoints.ofScheme p₁ (j₁ z₁) = StackPoints.ofScheme p₂ (j₂ z₂) := by
  intro U₁ p₁ hEt₁ Z₁ j₁ hClosed₁ e₁ hCompat₁ z₁ hGeneric₁
    U₂ p₂ hEt₂ Z₂ j₂ hClosed₂ e₂ hCompat₂ z₂ hGeneric₂
  -- `Zᵢ ⟶ D` is the first projection of `D ×_S h_{Uᵢ}`, transported along `eᵢ`.
  let i : D.W.toStack.toSchPseudofunctor ⟶ N.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver N.source D.W).left
  let pZ₁ : StackInGroupoids.Hom (schemeStack Z₁) D.W.toStack :=
    e₁.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p₁
  let pZ₂ : StackInGroupoids.Hom (schemeStack Z₂) D.W.toStack :=
    e₂.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p₂
  -- Each component-generic chart point is the generic point of `|D|`.
  have hgen {U Z : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (j : Z ⟶ U) (hClosed : AlgebraicGeometry.IsClosedImmersion j)
      (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} i p))
      (z : Z) (hGeneric : ∃ C ∈ irreducibleComponents Z, IsGenericPoint z C) :
      IsGenericPoint
        (StackPoints.ofScheme (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p) z)
        (Set.univ : Set (StackPoints D.W.toStack)) := by
    let pZ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack :=
      e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p
    -- `pZ : h_Z ⟶ D` is representable étale, hence induces a continuous open map `Z → |D|`.
    have hpZ_et : IsRepresentableWith (HoldsViaSome @Etale) pZ :=
      IsRepresentableWith.comp_equivalence e
        (twoFibreProductFst_isRepresentableWith_of_groupoidValued D.W.toStack.isGroupoid hEt)
    have hpZ_flat_lfp : IsRepresentableWith
        (HoldsViaSome (fun {V W : Scheme.{u}} (f : V ⟶ W) =>
          Flat f ∧ LocallyOfFinitePresentation f)) pZ := by
      rcases hpZ_et with ⟨hSource, hTarget, hRepresentations⟩
      refine ⟨hSource, hTarget, ?_⟩
      intro T q
      obtain ⟨R, hEtale⟩ := hRepresentations T q
      obtain ⟨π, hπ⟩ := hEtale
      refine ⟨R, ⟨π, ?_⟩⟩
      exact ⟨(Etale.iff_flat_and_formallyUnramified.mp hπ).1,
        (Etale.iff_flat_and_formallyUnramified.mp hπ).2.2⟩
    have hf_open : IsOpenMap (StackPoints.ofScheme pZ) :=
      etaleAtlas_isOpenMap pZ hpZ_flat_lfp
    have hf_cont : Continuous (StackPoints.ofScheme pZ) :=
      continuous_iff_coinduced_le.mpr
        (le_iSup₂ (f := fun (T : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack T) D.W.toStack) =>
          TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) Z pZ)
    -- `U` and hence `Z` are locally Noetherian, so `z` has a Noetherian open neighborhood.
    have hLFT : LocallyOfFiniteType (N.source.str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) :=
      chart_locallyOfFiniteType N.source N.sourceWhole.isFiniteType U p hEt
    have : IsLocallyNoetherian U :=
      LocallyOfFiniteType.isLocallyNoetherian
        (N.source.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
    have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
    -- Take an affine open neighborhood `A ⟶ Z` of `z`; `A` is a Noetherian topological space.
    let A : Scheme.{u} := Z.affineCover.X (Z.affineCover.idx z)
    let g : A ⟶ Z := Z.affineCover.f (Z.affineCover.idx z)
    have : IsLocallyNoetherian A := isLocallyNoetherian_of_isOpenImmersion g
    have : IsNoetherianRing Γ(A, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top A⟩
    have : TopologicalSpace.NoetherianSpace A := by
      have hsurj : Function.Surjective A.isoSpec.inv := fun x =>
        ⟨A.isoSpec.hom x, by simp⟩
      exact TopologicalSpace.noetherianSpace_of_surjective
        A.isoSpec.inv A.isoSpec.inv.continuous hsurj
    obtain ⟨a, ha⟩ := Z.affineCover.covers z
    -- Remove all irreducible components of `A` not containing `a` to get an open `W₁ ⊆ C` around `z`.
    rcases hGeneric with ⟨C, hCmem, hzC⟩
    let bad : Set (Set A) := {C' ∈ irreducibleComponents A | a ∉ C'}
    have hbad_fin : bad.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset (fun _ h => h.1)
    let K : Set A := ⋃ C' ∈ bad, C'
    have hK_closed : IsClosed K :=
      hbad_fin.isClosed_biUnion fun C' hC' => isClosed_of_mem_irreducibleComponents C' hC'.1
    have haK : a ∉ K := by
      simp only [K, Set.mem_iUnion, exists_prop, not_exists, not_and]
      intro C' hC'
      exact hC'.2
    let W₁ : Set Z := g '' Kᶜ
    have hW₁_open : IsOpen W₁ := g.isOpenEmbedding.isOpenMap _ hK_closed.isOpen_compl
    have hzW₁ : z ∈ W₁ := ⟨a, haK, ha⟩
    have hW₁_sub : W₁ ⊆ C := by
      rintro x ⟨y, hyK, rfl⟩
      let C' : Set A := irreducibleComponent y
      have hC'mem : C' ∈ irreducibleComponents A := irreducibleComponent_mem_irreducibleComponents y
      have hyC' : y ∈ C' := mem_irreducibleComponent
      have haC' : a ∈ C' := by
        by_contra hna
        exact hyK (Set.mem_biUnion ⟨hC'mem, hna⟩ hyC')
      have hC'_irr : IsIrreducible C' := hC'mem.1
      have hC''_irr : IsIrreducible (closure (g '' C')) :=
        (hC'_irr.image g g.continuous.continuousOn).closure
      have hzC'' : z ∈ closure (g '' C') :=
        subset_closure ⟨a, haC', ha⟩
      have hC_sub_C'' : C ⊆ closure (g '' C') := by
        rw [← hzC]
        exact closure_minimal (Set.singleton_subset_iff.mpr hzC'') isClosed_closure
      have hC''_sub_C : closure (g '' C') ⊆ C := hCmem.2 hC''_irr hC_sub_C''
      exact hC''_sub_C (subset_closure ⟨y, hyC', rfl⟩)
    -- Every nonempty open `O ⊆ |D|` meets the nonempty open `pZ(W₁)`, hence meets `C = closure {z}`.
    have : IrreducibleSpace (StackPoints D.W.toStack) := D.irreducible
    rw [IsGenericPoint, Set.eq_univ_iff_forall]
    intro q
    rw [mem_closure_iff]
    intro O hO hqO
    have hmeet : (Set.univ ∩ ((StackPoints.ofScheme pZ '' W₁) ∩ O)).Nonempty :=
      PreirreducibleSpace.isPreirreducible_univ _ _
        (hf_open _ hW₁_open) hO
        ⟨StackPoints.ofScheme pZ z, Set.mem_univ _, z, hzW₁, rfl⟩
        ⟨q, Set.mem_univ _, hqO⟩
    rcases hmeet with ⟨_, -, ⟨x, hxW₁, rfl⟩, hfxO⟩
    have hxC : x ∈ closure ({z} : Set Z) := by
      rw [hzC]
      exact hW₁_sub hxW₁
    have hzpre : ((StackPoints.ofScheme pZ ⁻¹' O) ∩ {z}).Nonempty :=
      mem_closure_iff.mp hxC (StackPoints.ofScheme pZ ⁻¹' O) (hf_cont.isOpen_preimage _ hO) hfxO
    rcases hzpre with ⟨w, hwO, rfl⟩
    exact ⟨StackPoints.ofScheme pZ w, hwO, rfl⟩
  have hgen₁ := hgen p₁ hEt₁ j₁ hClosed₁ e₁ z₁ hGeneric₁
  have hgen₂ := hgen p₂ hEt₂ j₂ hClosed₂ e₂ z₂ hGeneric₂
  -- An irreducible point space has one generic point.
  have heqD : StackPoints.ofScheme pZ₁ z₁ = StackPoints.ofScheme pZ₂ z₂ :=
    integralSubstack_genericPoint_eq N.source D pZ₁ z₁ hgen₁ pZ₂ z₂ hgen₂
  -- Inclusion on points is postcomposition with `i`, definitionally.
  have hmap {U : Scheme.{u}} (pZ : StackInGroupoids.Hom (schemeStack U) D.W.toStack) (z : U) :
      D.W.pointsMap (StackPoints.ofScheme pZ z) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp pZ i) z :=
    rfl
  -- Precomposition with a scheme morphism computes `ofScheme` on the target point.
  have precomp {U W : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack U) N.source.X)
      (a : W ⟶ U) (w : W) :
      StackPoints.ofScheme
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp t) w =
        StackPoints.ofScheme t (a w) := by
    refine Quot.sound ⟨Spec (W.residueField w),
      ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (a.residueFieldMap w), ⟨?_⟩⟩
    have hcomm : W.fromSpecResidueField w ≫ a =
        Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w) := by
      simp
    let F := N.source.X.toSchPseudofunctor
    let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
    let aW : (schemeStack U).toSchPseudofunctor.obj (.mk (op W)) := ⟨⟨a⟩⟩
    let e0 : ((F.map (𝟙 (Spec (W.residueField w))).op.toLoc).toFunctor.obj
        ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((t.app (.mk (op W))).toFunctor.obj ⟨⟨𝟙 W ≫ a⟩⟩))) ≅
        ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((t.app (.mk (op W))).toFunctor.obj aW)) :=
      (Cat.Hom.toNatIso (F.mapId (.mk (op (Spec (W.residueField w)))))).app _ ≪≫
        (F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
          ((t.app (.mk (op W))).toFunctor.mapIso (eqToIso (by dsimp [aW]; rw [Category.id_comp])))
    let e1 : ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((t.app (.mk (op W))).toFunctor.obj aW)) ≅
        ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((F.map a.op.toLoc).toFunctor.obj ((t.app (.mk (op U))).toFunctor.obj idU))) :=
      (F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.mapIso
        ((t.app (.mk (op W))).toFunctor.mapIso (eqToIso (by
            change aW = ⟨⟨a ≫ 𝟙 U⟩⟩; dsimp [aW]; rw [Category.comp_id])) ≪≫
          (Cat.Hom.toNatIso (t.naturality a.op.toLoc)).app idU)
    let e2 : ((F.map (W.fromSpecResidueField w).op.toLoc).toFunctor.obj
          ((F.map a.op.toLoc).toFunctor.obj ((t.app (.mk (op U))).toFunctor.obj idU))) ≅
        ((F.map (W.fromSpecResidueField w ≫ a).op.toLoc).toFunctor.obj
          ((t.app (.mk (op U))).toFunctor.obj idU)) :=
      (Cat.Hom.toNatIso (F.mapComp a.op.toLoc (W.fromSpecResidueField w).op.toLoc)).symm.app _
    let e3 : ((F.map (W.fromSpecResidueField w ≫ a).op.toLoc).toFunctor.obj
          ((t.app (.mk (op U))).toFunctor.obj idU)) ≅
        ((F.map (Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
          ((t.app (.mk (op U))).toFunctor.obj idU)) :=
      eqToIso (by rw [hcomm])
    let e4 : ((F.map (Spec.map (a.residueFieldMap w) ≫ U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
          ((t.app (.mk (op U))).toFunctor.obj idU)) ≅
        ((F.map (Spec.map (a.residueFieldMap w)).op.toLoc).toFunctor.obj
          ((F.map (U.fromSpecResidueField (a w)).op.toLoc).toFunctor.obj
            ((t.app (.mk (op U))).toFunctor.obj idU))) :=
      (Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField (a w)).op.toLoc
        (Spec.map (a.residueFieldMap w)).op.toLoc)).app _
    exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4
  -- The fibre-product square identifies the inclusion of `pZᵢ(zᵢ)` with `pᵢ(jᵢ(zᵢ))`.
  have hbridge {U Z : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
      (j : Z ⟶ U)
      (e : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack Z).toSchPseudofunctor (TauCeti.Stack.twoFiberProduct.{u + 1, u} i p))
      (hCompat : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack Z).toSchPseudofunctor.obj T),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i p).app T).toFunctor.obj
          ((e.hom.app T).toFunctor.obj φ)).down.as = φ.down.as ≫ j)
      (z : Z) :
      StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.vcomp (e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p) i) z =
        StackPoints.ofScheme p (j z) := by
    let pZ : StackInGroupoids.Hom (schemeStack Z) D.W.toStack :=
      e.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p
    let jSt := HodgeAtoms.Stack.ofPresheafHom (yoneda.map j)
    calc StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp pZ i) z
        = StackPoints.ofScheme (jSt.vcomp p) z := by
          dsimp [StackPoints.ofScheme]
          let T : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op Z)
          let idZ : (schemeStack Z).toSchPseudofunctor.obj T := ⟨⟨𝟙 Z⟩⟩
          let pull := (e.hom.app T).toFunctor.obj idZ
          refine coarseGenericPoint_eq_of_iso _ _ ?_ z
          have hleft : ((Pseudofunctor.StrongTrans.vcomp pZ i).app T).toFunctor.obj idZ =
              (i.app T).toFunctor.obj pull.fst := by
            have happ : (Pseudofunctor.StrongTrans.vcomp pZ i).app T =
                (pZ.app T ≫ i.app T) := rfl
            rw [happ]
            change (i.app T).toFunctor.obj ((pZ.app T).toFunctor.obj idZ) = _
            have happ₂ : pZ.app T =
                (e.hom.app T ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p).app T) := rfl
            rw [happ₂]
            change (i.app T).toFunctor.obj
                (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i p).app T).toFunctor.obj
                  ((e.hom.app T).toFunctor.obj idZ)) = _
            refine congrArg (i.app T).toFunctor.obj ?_
            rfl
          have hright : ((jSt.vcomp p).app T).toFunctor.obj idZ =
              (p.app T).toFunctor.obj pull.snd := by
            have happ : (jSt.vcomp p).app T = (jSt.app T ≫ p.app T) := rfl
            rw [happ]
            change (p.app T).toFunctor.obj ((jSt.app T).toFunctor.obj idZ) = _
            refine congrArg (p.app T).toFunctor.obj ?_
            have hobj : (jSt.app T).toFunctor.obj idZ =
                (⟨⟨𝟙 Z ≫ j⟩⟩ : (schemeStack U).toSchPseudofunctor.obj T) := rfl
            rw [hobj]
            apply ULift.ext
            apply Discrete.ext
            have hc := hCompat T idZ
            change pull.snd.down.as = idZ.down.as ≫ j at hc
            simpa [idZ, Category.id_comp] using hc.symm
          exact (eqToIso hleft).trans (pull.iso.trans (eqToIso hright).symm)
      _ = StackPoints.ofScheme p (j z) := precomp p j z
  have hbridge₁ := hbridge p₁ j₁ e₁ hCompat₁ z₁
  have hbridge₂ := hbridge p₂ j₂ e₂ hCompat₂ z₂
  exact (hbridge₁.symm.trans (hmap pZ₁ z₁).symm).trans
    (congrArg D.W.pointsMap heqD) |>.trans
    ((hbridge₂.symm.trans (hmap pZ₂ z₂).symm).symm)

end HodgeAtoms.Stack.IntegralSubstack
