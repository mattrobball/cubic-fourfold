module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A nonempty represented generic fibre forces the normalization-to-target map to have dense
point range: a point of the fibre lies over the generic target point. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_dense_range"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreDenseRange {K : Type u}
    [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    DenseRange (Points.map g.left.hom) := by
  classical
  -- The generic point of `B`, mapped into `M₂`, is generic in the points of `M₂`:
  -- the scheme-point map into `M₂` is continuous, the generic point of the integral
  -- scheme `B` is dense, and `jB` has dense point range.
  have hcontB : Continuous (fun v : B => Points.map jB (schemePoint B v)) :=
    continuous_iSup_rng (i := B)
      (continuous_iSup_rng (i := jB) continuous_coinduced_rng)
  have hschemePoint_surj : Function.Surjective (schemePoint B) := by
    intro p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ B := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hgenB : closure {Points.map jB (schemePoint B (genericPoint B))} = Set.univ := by
    have hd : Dense ({genericPoint B} : Set B) := by
      rw [dense_iff_closure_eq]
      exact @genericPoint_closure ↥B _ _ _
    have hsub : Set.range (fun v : B => Points.map jB (schemePoint B v)) ⊆
        closure {Points.map jB (schemePoint B (genericPoint B))} := by
      have h := hcontB.range_subset_closure_image_dense
        (s := ({genericPoint B} : Set B)) hd
      rwa [Set.image_singleton] at h
    have hrange : Set.range (fun v : B => Points.map jB (schemePoint B v)) =
        Set.range (Points.map jB) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨schemePoint B v, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨v, hv⟩ := hschemePoint_surj p
        exact ⟨v, by simp [hv]⟩
    apply Set.eq_univ_of_univ_subset
    rw [← hjB_dense.closure_range, ← hrange]
    exact closure_minimal hsub isClosed_closure
  -- A point of `F` over the generic point gives a point of `M₁` over the generic
  -- point of `M₂`.
  have hmem : Points.map jB (schemePoint B (genericPoint B)) ∈
      Set.range (Points.map g.left.hom) := by
    -- The generic point of `F` gives a field-valued point of `R.space`; its object
    -- in the represented 2-fibre product has a source component over `M₁` and a
    -- base component `s` over `Spec K(B)`, and the pullback isomorphism identifies
    -- the `M₂`-point of the source component with the generic `M₂`-point
    -- restricted along `s`.
    let bF : Scheme.{u} := Spec (F.residueField (genericPoint F))
    have hFspec : IsSpecOfField bF :=
      IsSpecOfField.ofSpec (F.residueField (genericPoint F)) (Field.toIsField _)
    let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
      show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
    let tB : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
    let xR : R.space.obj (op bF) :=
      e.hom.app (op bF) (F.fromSpecResidueField (genericPoint F))
    let P := R.objOf xR
    let aM₁pt : M₁.left.obj.obj (op bF) :=
      pt M₁.left.obj ((iν.left.app ⟨op bF⟩).toFunctor.obj P.fst)
    let s : bF ⟶ Spec (B.residueField (genericPoint B)) :=
      pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) P.snd
    refine ⟨Points.mk ⟨bF, hFspec, aM₁pt⟩, ?_⟩
    rw [Points.map_mk, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨bF, hFspec, 𝟙 bF, s, ?_⟩
    have hiso : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        (((Pseudofunctor.StrongTrans.vcomp iν.left gStack.left).app ⟨op bF⟩).toFunctor.obj
          P.fst) =
        Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
          ((tB.app ⟨op bF⟩).toFunctor.obj P.snd) :=
      Pseudofunctor.ofPresheaf.eq_of_hom P.iso.hom
    have hL : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        (((Pseudofunctor.StrongTrans.vcomp iν.left gStack.left).app ⟨op bF⟩).toFunctor.obj
          P.fst) =
        g.left.hom.app (op bF) aM₁pt := by
      have hg_app : ∀ z : (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor.obj ⟨op bF⟩,
          Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
            ((gStack.left.app ⟨op bF⟩).toFunctor.obj z) =
          g.left.hom.app (op bF) (pt M₁.left.obj z) := by
        intro z
        rw [hg_eq]
        exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      exact hg_app ((iν.left.app ⟨op bF⟩).toFunctor.obj P.fst)
    have hR : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
        ((tB.app ⟨op bF⟩).toFunctor.obj P.snd) =
        M₂.left.obj.map s.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      have ht_app : ∀ w : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
            ⟨op bF⟩,
          Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              ⟨op bF⟩).toFunctor.obj w) =
          M₂.left.obj.map
            (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w).op
            (jB.app (op (Spec (B.residueField (genericPoint B))))
              (B.fromSpecResidueField (genericPoint B))) := by
        intro w
        have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op bF)
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              ⟨op bF⟩).toFunctor.obj w) =
            ((yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op bF))
              (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w) :=
          Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
        rw [h1]
        show jB.app (op bF)
            ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) w) ≫
              B.fromSpecResidueField (genericPoint B)) = _
        exact jB.naturality_apply _ _
      exact ht_app P.snd
    have heq : g.left.hom.app (op bF) aM₁pt =
        M₂.left.obj.map s.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      rw [← hL, ← hR]
      exact hiso
    simpa using heq
  -- Hence the range of `g` contains a generic point, so it is dense.
  have hclosure : closure (Set.range (Points.map g.left.hom)) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hgenB]
    exact closure_mono (Set.singleton_subset_iff.mpr hmem)
  exact dense_iff_closure_eq.mpr hclosure

end HodgeAtoms.Stack
