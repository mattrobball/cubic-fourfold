module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The mate of an invertible comparison between right adjoints along a commutative
square of left adjoints is invertible. Its transpose is the composite of the inverse
square comparison, the pulled-back counit and the comparison; postcomposition with it
is bijective on hom-sets out of objects in the image of the equivalence on the left,
and essential surjectivity then supplies a two-sided inverse. -/
theorem mateIsoOfAdjunctionSquare {C₁ C₂ C₁' C₂' : Type*} [Category C₁] [Category C₂]
    [Category C₁'] [Category C₂']
    {L : C₁ ⥤ C₂} {Rr : C₂ ⥤ C₁} {L' : C₁' ⥤ C₂'} {Rr' : C₂' ⥤ C₁'}
    {H : C₁ ⥤ C₁'} {G : C₂ ⥤ C₂'}
    (adj : L ⊣ Rr) (adj' : L' ⊣ Rr') [H.IsEquivalence] [G.IsEquivalence]
    (α : (L ⋙ G) ≅ (H ⋙ L'))
    {M : C₂} {N : C₂'} (b : G.obj M ≅ N) :
    ∃ c : H.obj (Rr.obj M) ≅ Rr'.obj N,
      α.hom.app (Rr.obj M) ≫ L'.map c.hom ≫ adj'.counit.app N
        = G.map (adj.counit.app M) ≫ b.hom := by
  have hmate : L'.map (adj'.homEquiv _ _
        (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)) ≫ adj'.counit.app N
      = α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom := by
    have hh := adj'.homEquiv_counit _ _
      (adj'.homEquiv _ _ (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom))
    rw [Equiv.symm_apply_apply] at hh
    exact hh.symm
  have hbij : ∀ X : C₁, Function.Bijective (fun g₀ : H.obj X ⟶ H.obj (Rr.obj M) => g₀ ≫
      adj'.homEquiv _ _ (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)) := by
    intro X
    constructor
    · intro g₁ g₂ hg
      obtain ⟨u₁, hu₁⟩ := Functor.Full.map_surjective g₁
      obtain ⟨u₂, hu₂⟩ := Functor.Full.map_surjective g₂
      have nat1 : L'.map g₁ ≫ α.inv.app (Rr.obj M) = α.inv.app X ≫ G.map (L.map u₁) := by
        have hh := α.inv.naturality u₁
        rw [← hu₁]
        simpa using hh
      have nat2 : L'.map g₂ ≫ α.inv.app (Rr.obj M) = α.inv.app X ≫ G.map (L.map u₂) := by
        have hh := α.inv.naturality u₂
        rw [← hu₂]
        simpa using hh
      have nat1' : ∀ s : G.obj (L.obj (Rr.obj M)) ⟶ N,
          L'.map g₁ ≫ α.inv.app (Rr.obj M) ≫ s = α.inv.app X ≫ G.map (L.map u₁) ≫ s :=
        fun s => by rw [← Category.assoc, nat1, Category.assoc]
      have nat2' : ∀ s : G.obj (L.obj (Rr.obj M)) ⟶ N,
          L'.map g₂ ≫ α.inv.app (Rr.obj M) ≫ s = α.inv.app X ≫ G.map (L.map u₂) ≫ s :=
        fun s => by rw [← Category.assoc, nat2, Category.assoc]
      have e1 : L'.map g₁ ≫ (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)
          = L'.map g₂ ≫ (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) := by
        have hh := congrArg (adj'.homEquiv _ _).symm hg
        dsimp only at hh
        simp only [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] at hh
        exact hh
      simp only [nat1', nat2', ← Functor.map_comp_assoc] at e1
      have e2 := (cancel_epi (α.inv.app X)).1 e1
      have e3 := (cancel_mono b.hom).1 e2
      have e4 : L.map u₁ ≫ adj.counit.app M = L.map u₂ ≫ adj.counit.app M :=
        Functor.Faithful.map_injective e3
      have hε1 : (adj.homEquiv X M).symm u₁ = L.map u₁ ≫ adj.counit.app M :=
        adj.homEquiv_counit X M u₁
      have hε2 : (adj.homEquiv X M).symm u₂ = L.map u₂ ≫ adj.counit.app M :=
        adj.homEquiv_counit X M u₂
      have hsymm : (adj.homEquiv X M).symm u₁ = (adj.homEquiv X M).symm u₂ := by
        rw [hε1, hε2]; exact e4
      have huu : u₁ = u₂ := by
        have hh := congrArg (adj.homEquiv X M) hsymm
        rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hh
      rw [← hu₁, ← hu₂, huu]
    · intro k
      set φk := (adj'.homEquiv _ _).symm k with hφk
      have hsurj : ∃ w : L.obj X ⟶ M, G.map w = (α.hom.app X ≫ φk) ≫ b.inv :=
        Functor.Full.map_surjective _
      obtain ⟨w, hw⟩ := hsurj
      refine ⟨H.map (adj.homEquiv X M w), ?_⟩
      set u := adj.homEquiv X M w with hu
      have hwε : L.map u ≫ adj.counit.app M = w := by
        have hh := adj.homEquiv_counit X M u
        rw [hu, Equiv.symm_apply_apply] at hh
        exact hh.symm
      have nat : L'.map (H.map u) ≫ α.inv.app (Rr.obj M)
          = α.inv.app X ≫ G.map (L.map u) := by
        have hh := α.inv.naturality u
        simpa using hh
      have nat' : ∀ s : G.obj (L.obj (Rr.obj M)) ⟶ N,
          L'.map (H.map u) ≫ α.inv.app (Rr.obj M) ≫ s
            = α.inv.app X ≫ G.map (L.map u) ≫ s :=
        fun s => by rw [← Category.assoc, nat, Category.assoc]
      show H.map u ≫ adj'.homEquiv _ _
          (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) = k
      rw [← adj'.homEquiv_naturality_left, ← Equiv.eq_symm_apply, ← hφk]
      simp only [Category.assoc, nat', ← Functor.map_comp_assoc, hwε, hw]
      simp
  have hchom : IsIso (adj'.homEquiv _ _
      (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)) := by
    obtain ⟨X₀, ⟨i₀⟩⟩ := Functor.EssSurj.mem_essImage H (Rr'.obj N)
    obtain ⟨g₀, hg₀⟩ := (hbij X₀).2 i₀.hom
    have hg₀' : g₀ ≫ adj'.homEquiv _ _
        (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) = i₀.hom := hg₀
    have hd : (i₀.inv ≫ g₀) ≫ adj'.homEquiv _ _
        (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) = 𝟙 _ := by
      rw [Category.assoc, hg₀']
      exact Iso.inv_hom_id i₀
    have hother : adj'.homEquiv _ _
        (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) ≫ (i₀.inv ≫ g₀) = 𝟙 _ := by
      refine (hbij (Rr.obj M)).1 ?_
      show (adj'.homEquiv _ _
          (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom) ≫ (i₀.inv ≫ g₀)) ≫
          adj'.homEquiv _ _ (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)
        = 𝟙 _ ≫ adj'.homEquiv _ _
          (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)
      rw [Category.assoc, hd, Category.id_comp, Category.comp_id]
    exact ⟨⟨i₀.inv ≫ g₀, hother, hd⟩⟩
  refine ⟨asIso (adj'.homEquiv _ _
    (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)), ?_⟩
  show α.hom.app (Rr.obj M) ≫ L'.map (adj'.homEquiv _ _
      (α.inv.app (Rr.obj M) ≫ G.map (adj.counit.app M) ≫ b.hom)) ≫ adj'.counit.app N
    = G.map (adj.counit.app M) ≫ b.hom
  rw [hmate, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- The mate of an invertible module comparison along a commutative square of
ringed-topos morphisms is invertible: its transpose is the composite of the
square comparison, the counit and the comparison, and postcomposition with it
is bijective on every hom-set out of an object in the image of the left-hand
equivalence. -/
theorem markedMateExists (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (N : SheafOfModules.{u+1} (ringCatSheaf S'))
    [(modulePullback R R' h).IsEquivalence] [(modulePullback S S' g).IsEquivalence]
    (b : (modulePullback S S' g).obj M ≅ N) :
    let T := (moduleDirectImage f).obj M
    let a := (modulePullbackCompIso f g).inv.app T ≫ (modulePullbackTwoIso e).hom.app T ≫
      (modulePullbackCompIso h f').hom.app T
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app M
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N
    ∃ (c : (modulePullback R R' h).obj T ≅ (moduleDirectImage f').obj N),
      a ≫ (modulePullback R' S' f').map c.hom ≫ ε' = (modulePullback S S' g).map ε ≫ b.hom := by
  intro T a ε ε'
  obtain ⟨c, hc⟩ := mateIsoOfAdjunctionSquare (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction R' S' f')
    ((modulePullbackCompIso f g).symm.trans
      ((modulePullbackTwoIso e).trans (modulePullbackCompIso h f'))) b
  exact ⟨c, hc⟩

end HodgeAtoms.Stack
