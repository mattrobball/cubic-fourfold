module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_chart_object.over_lift
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_incl_presheaf_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_atlas_jointly_surjective
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Object half of the coproduct chart from an algebraic-space coproduct: given a coproduct
`S` in algebraic spaces of the underlying algebraic spaces of a finite family of charts over
`U`, the chart maps and the structure maps to `U` glue to a chart presented by `S` (an
isomorphism from its underlying algebraic space to `S`), with legs over `U` whose underlying
algebraic-space maps followed by the presentation are the coproduct inclusions. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists.chart_object"]
theorem affineSlice_coproductChart_of_algSpaceCoproduct (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (S : AlgSpace.{u}) (inj : ∀ k, (W' k).left.V ⟶ S)
    (hcol : IsColimit (Cofan.mk S inj)) :
    ∃ (Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (leg : ∀ k, (W' k).left ⟶ Vchart) (hV : Vchart ⟶ U)
      (ψ : Vchart.V ≅ S),
      (∀ k, EtaleSiteHom.φ (leg k) ≫ ψ.hom = inj k) ∧
      ∀ k, leg k ≫ hV = (W' k).hom := by
  let f : S ⟶ U.V := hcol.desc (Cofan.mk U.V (fun k => EtaleSiteHom.φ (W' k).hom))
  have hf (k : Fin n) : inj k ≫ f = EtaleSiteHom.φ (W' k).hom := by
    exact hcol.fac (Cofan.mk U.V (fun i => EtaleSiteHom.φ (W' i).hom)) ⟨k⟩
  have hetInj (k : Fin n) : IsEtaleSpaceHom (inj k ≫ f) := by
    rw [hf k]
    exact isEtaleSpaceHom_of_stackMaps_repEtale _ (W' k).left.v U.v
      (EtaleSiteHom.iso (W' k).hom) (W' k).left.isEtale U.isEtale
  have het : IsEtaleSpaceHom f := by
    classical
    -- Present S by the disjoint union of the presentations of its summands.
    have hp (k : Fin n) : Nonempty (EtalePresentation (W' k).left.V.obj) := by
      obtain ⟨A, a, ha⟩ := (W' k).left.V.property.exists_etaleAtlas
      exact ⟨⟨A, a, ha⟩⟩
    let π := fun k => Classical.choice (hp k)
    let A := fun j : ULift.{u} (Fin n) => (π j.down).U
    let a : ∀ j, yoneda.obj (A j) ⟶ S.obj :=
      fun j => (π j.down).a ≫ (inj j.down).hom
    have : MorphismProperty.IsStableUnderComposition
        (@Etale : MorphismProperty Scheme.{u}) :=
      AlgebraicGeometry.Etale.instIsMultiplicativeScheme.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition
        (P := (@Etale : MorphismProperty Scheme.{u})) (F := CategoryTheory.yoneda)
    have ha (j) : MorphismProperty.presheaf @Etale (a j) :=
      MorphismProperty.comp_mem _ _ _ (π j.down).isEtaleAtlas.etale
        (coproductIncl_presheaf_etale inj hcol j.down)
    have hZ : Presieve.IsSheaf Scheme.zariskiTopology S.obj :=
      Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
        Scheme.zariskiPrecoverage_le_fppfPrecoverage)
        ((isSheaf_iff_isSheaf_of_type _ _).1 S.property.isSheaf)
    obtain ⟨b, hab⟩ := exists_yoneda_sigma_desc hZ a
    have hb : EtaleAtlas b := by
      apply EtaleAtlas.of_sigma (S.property.representableDiagonal.relativelyRepresentable b) hab ha
      intro T t x
      have hcol' : IsColimit (Cofan.mk S (fun j : ULift.{u} (Fin n) => inj j.down)) := by
        refine Cofan.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
        · exact hcol.desc (Cocone.mk s.pt
            (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩))
        · intro j
          exact hcol.fac (Cocone.mk s.pt
            (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) ⟨j.down⟩
        · apply hcol.uniq (Cocone.mk s.pt
            (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) m
          exact fun i => hm (ULift.up i.as)
      exact coproductAtlas_jointlySurjective (I := ULift.{u} (Fin n))
        (Z := fun j => (W' j.down).left.V) (W := S)
        (fun j => inj j.down) hcol' (fun j => π j.down) ha t x
    -- Over a test scheme, the pullback of b is a scheme atlas of the fibre product.
    refine isEtaleSpaceHom_of_isPullback f fun T t => ?_
    have hP := isAlgebraicSpace_pullback f.hom t S.property
      (IsAlgebraicSpace.yoneda_obj T) U.V.property
    have h := IsPullback.of_hasPullback f.hom t
    refine ⟨_, hP, _, _, h, ?_⟩
    have r := U.V.property.representableDiagonal.relativelyRepresentable (b ≫ f.hom)
    let m := h.lift (r.fst t ≫ b) (yoneda.map (r.snd t))
      (by rw [Category.assoc]; exact r.w t)
    have hm₁ : m ≫ pullback.fst f.hom t = r.fst t ≫ b := h.lift_fst _ _ _
    have hm₂ : m ≫ pullback.snd f.hom t = yoneda.map (r.snd t) := h.lift_snd _ _ _
    have sq : IsPullback (r.fst t) m b (pullback.fst f.hom t) :=
      IsPullback.of_bot (by rw [hm₂]; exact r.isPullback t) hm₁.symm h
    have rm := hP.representableDiagonal.relativelyRepresentable m
    have hm : EtaleAtlas m := EtaleAtlas.of_snd rm
      (fun _ g => hb.etale.property _ _ _ ((rm.isPullback g).paste_horiz sq))
      (fun _ g => hb.surjective.property _ _ _ ((rm.isPullback g).paste_horiz sq))
    refine (holdsViaSome_iff_exists _).2 ⟨⟨_, m, hm⟩, ?_⟩
    show Etale (yoneda.preimage (m ≫ pullback.snd f.hom t))
    rw [hm₂, Functor.preimage_map]
    -- On each open summand the projection is the base change of an étale composite.
    have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    let 𝒱 := (sigmaOpenCover A).pullback₁ (r.fst' t)
    refine IsZariskiLocalAtSource.of_openCover 𝒱 fun (j : ULift.{u} (Fin n)) => ?_
    have hj := ((IsPullback.of_hasPullback (r.fst' t) (Sigma.ι A j)).flip.map yoneda).paste_vert
      (r.isPullback' t)
    rw [← Functor.map_comp, ← Category.assoc, hab] at hj
    let d : AlgSpace.ofScheme.obj (A j) ⟶ (W' j.down).left.V :=
      ObjectProperty.homMk (π j.down).a
    have hd := isEtaleSpaceHom_comp d (inj j.down ≫ f)
      (isEtaleSpaceHom_of_etaleAtlas d (π j.down).isEtaleAtlas) (hetInj j.down)
    obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).mp hd).2.2 T
      (HodgeAtoms.Stack.ofPresheafHom t)
    obtain ⟨q, hq⟩ := SpaceRep.exists_isPullback
      (X := AlgSpace.ofScheme.obj (A j)) (Y := U.V)
      (m := HodgeAtoms.Stack.ofPresheafHom (d ≫ inj j.down ≫ f).hom)
      (T := T) (t := HodgeAtoms.Stack.ofPresheafHom t) R
    have hq' : IsPullback q R.toBase ((π j.down).a ≫ (inj j.down).hom ≫ f.hom) t := hq
    change IsPullback _ _ (((π j.down).a ≫ (inj j.down).hom) ≫ f.hom) _ at hj
    rw [Category.assoc] at hj
    let e := hq'.isoIsPullback _ _ hj
    have he : e.hom ≫ yoneda.map (𝒱.f j ≫ r.snd t) = R.toBase :=
      hq'.isoIsPullback_hom_snd _ _ hj
    obtain ⟨ρ, hρ⟩ := (holdsViaSome_iff_exists _).1 hR
    refine (holdsViaSome_etale_iff_scheme_etale_component _).1
      ((holdsViaSome_iff_exists _).2 ⟨⟨_, _, ρ.isEtaleAtlas.comp_iso e⟩, ?_⟩)
    change Etale (yoneda.preimage ((ρ.a ≫ e.hom) ≫ yoneda.map (𝒱.f j ≫ r.snd t)))
    rw [Category.assoc, he]
    exact hρ
  -- Use the map to U to define the chart map, so the comparison over U is the identity.
  let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    ⟨S, _, compositionRepresentableEtale _ U.v ((isEtaleSpaceHom_iff f).mp het) U.isEtale⟩
  let g : V ⟶ U := EtaleSiteHom.mk f (Iso.refl _)
  have hleg (k : Fin n) : ∃ l : (W' k).left ⟶ V,
      EtaleSiteHom.φ l = inj k ∧ l ≫ g = (W' k).hom :=
    etaleSite_overLift (W' k).hom g (inj k) (hf k)
  choose leg hφ hover using hleg
  exact ⟨V, leg, g, Iso.refl _, fun k => (Category.comp_id _).trans (hφ k), hover⟩

end HodgeAtoms.Stack
