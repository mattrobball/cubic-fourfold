module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.EffectiveEpi.Coproduct
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace HodgeAtoms.Stack

/-- The direct image of `f_u`, read on the chart subcategory, is restriction along
the chart inclusion. The comparison with restricted Yoneda is `Iso.refl`, because
`(f_u).R ⋙ sheafToPresheaf` is definitionally the restricted Yoneda functor of `u`. -/
@[no_expose]
noncomputable def bigFlatSmallDirectImageComparison {C D E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (p : E ⥤ C) (q : E ⥤ D)
    (u : C ⥤ Sheaf K (Type w)) [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun
        (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (hChart : (p ⋙ u) ≅ (q ⋙ yoneda) ⋙ (presheafToSheaf K (Type w))) :
    (f_u J K u h_sieve).R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op := by
  -- The direct image of `f_u`, as a presheaf, is the restricted Yoneda functor.
  have stepR : (f_u J K u h_sieve).R ⋙ sheafToPresheaf J (Type w) ≅
      Presheaf.restrictedYoneda u :=
    Iso.refl _
  -- Restricted Yoneda of a composite is whiskered restricted Yoneda.
  have compIso : ∀ {A B : Type w} [Category.{w} A] [Category.{w} B]
      (F : A ⥤ B) (G : B ⥤ Sheaf K (Type w)),
      Presheaf.restrictedYoneda (F ⋙ G) ≅
        Presheaf.restrictedYoneda G ⋙ (Functor.whiskeringLeft _ _ _).obj F.op :=
    fun F G => Iso.refl _
  have stepCompP : Presheaf.restrictedYoneda u ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      Presheaf.restrictedYoneda (p ⋙ u) :=
    (compIso p u).symm
  -- Transport along the chart isomorphism.
  have stepChart : Presheaf.restrictedYoneda (p ⋙ u) ≅
      Presheaf.restrictedYoneda ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type w)) :=
    NatIso.ofComponents (fun (G : Sheaf K (Type w)) =>
      (NatIso.ofComponents (fun (e : Eᵒᵖ) =>
        (Equiv.mk (fun f => hChart.inv.app e.unop ≫ f)
          (fun g => hChart.hom.app e.unop ≫ g)
          (fun f => by simp [← Category.assoc])
          (fun g => by simp [← Category.assoc])).toIso)
        (by
          intro X Y φ
          ext f
          simp [← Category.assoc]
          have h := hChart.inv.naturality φ.unop
          simp only [Functor.comp_map] at h
          rw [← h])))
    (by
        intro X Y φ
        ext f
        simp [← Category.assoc])
  -- Restricted Yoneda of sheafified Yoneda is the underlying presheaf.
  have stepYoneda : Presheaf.restrictedYoneda (yoneda ⋙ presheafToSheaf K (Type w)) ≅
      sheafToPresheaf K (Type w) :=
    NatIso.ofComponents (fun (G : Sheaf K (Type w)) =>
      (NatIso.ofComponents (fun (d : Dᵒᵖ) =>
        (((sheafificationAdjunction K (Type w)).homEquiv _ _).trans
          yonedaEquiv).toIso)
        (by
          intro X Y φ
          ext x
          simp [Adjunction.homEquiv]
          rw [yonedaEquiv_naturality']
          apply congrArg yonedaEquiv
          change (sheafificationAdjunction K (Type w)).unit.app (yoneda.obj Y.unop) ≫
              (sheafToPresheaf K (Type w)).map
                ((presheafToSheaf K (Type w)).map (yoneda.map φ.unop)) ≫ x.hom =
            yoneda.map φ.unop ≫
              ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj X.unop) ≫ x.hom)
          have hnat := (sheafificationAdjunction K (Type w)).unit.naturality
            (yoneda.map φ.unop)
          simp only [Functor.id_map, Functor.comp_map] at hnat
          rw [← Category.assoc, ← hnat, Category.assoc])))
    (by
        intro X Y φ
        ext x
        simp [Adjunction.homEquiv]
        rw [← Category.assoc, yonedaEquiv_comp])
  have stepD : Presheaf.restrictedYoneda ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type w)) ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op :=
    compIso q (yoneda ⋙ presheafToSheaf K (Type w)) ≪≫
      Functor.isoWhiskerRight stepYoneda _
  exact (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight stepR _ ≪≫
    stepCompP ≪≫ stepChart ≪≫ stepD

/-- For a sheaf-valued functor satisfying the `f_u` hypotheses and agreeing
on a sub-site with sheafified Yoneda along the inclusion into the target,
the direct image of `f_u`, read on the sub-site, is the restriction. Step
of `big_flat_small_etale_geometric_morphism`. -/
@[blueprint "big_flat_small_direct_image_iso"]
theorem bigFlatSmallDirectImageIso {C D E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} E] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (p : E ⥤ C) (q : E ⥤ D)
    (u : C ⥤ Sheaf K (Type w)) [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun
        (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]
    (hChart : (p ⋙ u) ≅ (q ⋙ yoneda) ⋙ (presheafToSheaf K (Type w))) :
    Nonempty ((f_u J K u h_sieve).R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) :=
  ⟨bigFlatSmallDirectImageComparison J K p q u h_sieve hChart⟩

end HodgeAtoms.Stack
