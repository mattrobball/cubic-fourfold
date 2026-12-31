module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api

/-!
# Total-category inclusion for a contained big fppf site

For `B` contained in `B'` (`AlgebraicGeometry.IsContained`) and any stack `𝒴` over the
terminal scheme, the inclusion of sites induces a functor between the total categories of
the restrictions of `𝒴` to `B` and to `B'`: it is the identity on fibres, sends bases by
`AlgebraicGeometry.inclusionOver`, strictly commutes with the structure functors, and is
fully faithful. This is the change-of-site functor used when restricting a point of the
larger site to the smaller one.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- **The total-category inclusion for a contained big fppf site.** For a stack `𝒴` over
the terminal scheme, there is a functor between the total categories of its restrictions
to `B` and to `B'`, induced by the inclusion of sites: on the underlying total objects it
keeps the fibre and maps the base by `inclusionOver`; after reading the total category
back as `ToBigFppfObj` it is that functor; it strictly commutes with the structure
functors to the sites over the terminal scheme; and both it and the induced functor on
`ToBigFppfObj` are fully faithful. -/
@[blueprint "total_inclusion_of_isContained"]
theorem exists_totalInclusion_of_isContained
    (B B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (hSB' : B'.Contains (⊤_ Scheme.{u}))
    (hBB' : Stacks.AlgebraicGeometry.IsContained (τ := Stacks.AlgebraicGeometry.CoveringTopology.fppf) B B')
    (𝒴 : StackOver (⊤_ Scheme.{u})) :
    ∃ (Ftot : (toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒴).val.obj ⥤
        (toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒴).val.obj)
      (F : ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒴 ⥤ ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒴),
      (∀ a, F.obj a = ⟨⟨(Stacks.AlgebraicGeometry.inclusionOver hBB' (⊤_ Scheme.{u}) hSB).obj a.base, a.fiber⟩, a.str_eq⟩) ∧
      (∀ {a b} (f : a ⟶ b), (F.map f).base ≍ (Stacks.AlgebraicGeometry.inclusionOver hBB' (⊤_ Scheme.{u}) hSB).map f.base) ∧
      (∀ {a b} (f : a ⟶ b), (F.map f).fiber ≍ f.fiber) ∧
      Ftot ⋙ (toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒴).val.p =
        (toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒴).val.p ⋙
          Stacks.AlgebraicGeometry.inclusionOver hBB' (⊤_ Scheme.{u}) hSB ∧
      Ftot ⋙ toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴 =
        toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ F ∧
      Ftot.Full ∧ Ftot.Faithful ∧ F.Full ∧ F.Faithful := by
  classical
  set inclSch : B.Schemes ⥤ B'.Schemes :=
    Stacks.AlgebraicGeometry.inclusion (Classical.choose hBB') with hinclSch
  set inclTop : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' (⊤_ Scheme.{u}) hSB' :=
    Stacks.AlgebraicGeometry.inclusionOver hBB' _ hSB with hinclTop
  have hTop_post : inclTop = Over.post inclSch := rfl
  have hSchFF : inclSch.FullyFaithful := by
    refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
    · intro X Y g
      exact ObjectProperty.homMk g.hom
    · intro X Y g
      rfl
    · intro X Y f
      rfl
  have hTopFF : inclTop.FullyFaithful := by
    rw [hTop_post]
    exact Functor.FullyFaithful.over _ _ hSchFF
  have hTopFull : inclTop.Full := hTopFF.full
  have hTopFaithful : inclTop.Faithful := hTopFF.faithful

  have incl_exists : ∃ F : ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒴 ⥤
        ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒴,
      (∀ a, F.obj a = ⟨⟨inclTop.obj a.base, a.fiber⟩, a.str_eq⟩) ∧
      (∀ {a b} (f : a ⟶ b), (F.map f).base ≍ inclTop.map f.base) ∧
      (∀ {a b} (f : a ⟶ b), (F.map f).fiber ≍ f.fiber) ∧
      F.Full ∧ F.Faithful := by
    haveI := hTopFull
    haveI := hTopFaithful
    let objF : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒴 →
        StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒴 :=
      fun a => ⟨⟨inclTop.obj a.base, a.fiber⟩, a.str_eq⟩
    let mapF : ∀ {a b : StacksBridge.ToBigFppfObj B (⊤_ Scheme.{u}) hSB 𝒴},
        (a ⟶ b) → (objF a ⟶ objF b) :=
      fun f => ⟨inclTop.map f.base, f.fiber⟩
    refine ⟨{ obj := objF
              map := @mapF
              map_id := ?_
              map_comp := ?_ }, fun a => rfl, fun f => HEq.rfl, fun f => HEq.rfl, ?_, ?_⟩
    · intro a
      apply StacksBridge.ToBigFppfHom.ext
      · show Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 a) =
          Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (objF a)) ≫ eqToHom _
        rw [StacksBridge.toBigFppfObj_id_fiber B (⊤_ Scheme.{u}) hSB a,
          StacksBridge.toBigFppfObj_id_fiber B' (⊤_ Scheme.{u}) hSB' (objF a)]
        exact (Category.comp_id _).symm
      · show inclTop.map (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 a)) =
          𝟙 (inclTop.obj a.base)
        rw [StacksBridge.toBigFppfObj_id_base]
        exact inclTop.map_id a.base
    · intro a b c f g
      apply StacksBridge.ToBigFppfHom.ext
      · show Pseudofunctor.CoGrothendieck.Hom.fiber (f ≫ g) =
          Pseudofunctor.CoGrothendieck.Hom.fiber (mapF f ≫ mapF g) ≫ eqToHom _
        simp only [StacksBridge.toBigFppfObj_comp_fiber]
        exact (Category.comp_id _).symm
      · show inclTop.map (Pseudofunctor.CoGrothendieck.Hom.base (f ≫ g)) =
          inclTop.map f.base ≫ inclTop.map g.base
        rw [StacksBridge.toBigFppfObj_comp_base]
        exact inclTop.map_comp f.base g.base
    · constructor
      intro X Y ψ
      obtain ⟨baseΛ, hbaseΛ⟩ := inclTop.map_surjective ψ.base
      have hEq : ψ.base.left.hom = baseΛ.left.hom :=
        (congrArg (fun m => m.left.hom) hbaseΛ).symm
      refine ⟨⟨baseΛ, ψ.fiber ≫ eqToHom (congrArg
        (fun k : _ ⟶ _ => (𝒴.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj Y.fiber) hEq)⟩, ?_⟩
      apply StacksBridge.ToBigFppfHom.ext hbaseΛ
      rfl
    · constructor
      intro X Y f g h
      obtain ⟨bf, ff⟩ := f
      obtain ⟨bg, fg⟩ := g
      have hb : bf = bg := inclTop.map_injective (congrArg Pseudofunctor.CoGrothendieck.Hom.base h)
      subst hb
      change (⟨inclTop.map bf, ff⟩ : StacksBridge.ToBigFppfHom (objF X) (objF Y)) =
        ⟨inclTop.map bf, fg⟩ at h
      cases h
      rfl
  obtain ⟨F, hFobj, hFbase, hFfiber, hFfull, hFfaithful⟩ := incl_exists
  have transport_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y X' Y' : C} (e : X = X')
      (e' : Y = Y') (φ : X ⟶ Y) (ψ : X' ⟶ Y'), HEq φ ψ →
      φ = eqToHom e ≫ ψ ≫ eqToHom e'.symm := by
    intro C _ X Y X' Y' e e' φ ψ h
    cases e
    cases e'
    rw [eq_of_heq h]
    simp
  have eqToHom_heq3 : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ X₂ Y₁ Y₂ : C} (eX : X₁ = X₂)
      (eY : Y₁ = Y₂) (e₁ : X₁ = Y₁) (e₂ : X₂ = Y₂), HEq (eqToHom e₁) (eqToHom e₂) := by
    intro C _ X₁ X₂ Y₁ Y₂ eX eY e₁ e₂
    cases eX
    cases eY
    cases e₁
    cases e₂
    exact HEq.rfl

  have hproj : F ⋙ toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴 =
      toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ inclTop := by
    have hbaseF : ∀ a, (F.obj a).base = inclTop.obj a.base :=
      fun a => congrArg (fun z : StacksBridge.ToBigFppfObj B' (⊤_ Scheme.{u}) hSB' 𝒴 => z.base)
        (hFobj a)
    have hobjF : ∀ a, (F ⋙ StacksBridge.toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴).obj a =
        (StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ inclTop).obj a :=
      fun a => (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a)).trans
        ((hbaseF a).trans
          (congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a).symm))
    refine CategoryTheory.Functor.ext hobjF (fun a b f => ?_)
    refine transport_eq (hobjF a) (hobjF b) _ _ ?_
    have h1 : HEq ((F ⋙ StacksBridge.toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴).map f)
        (eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a)) ≫
          (F.map f).base ≫
          eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b)).symm) :=
      heq_of_eq (StacksBridge.toBigFppfProj_map B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.map f))
    have h2a : HEq ((F.map f).base ≫
          eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b)).symm)
        (inclTop.map f.base ≫ eqToHom (hbaseF b).symm) :=
      heq_comp (hbaseF a) (hbaseF b)
        (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b))
        (hFbase f)
        (eqToHom_heq3 (hbaseF b)
          (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b))
          (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b)).symm
          (hbaseF b).symm)
    have h2 : HEq (eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a)) ≫
          (F.map f).base ≫
          eqToHom (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b)).symm)
        (eqToHom (hbaseF a) ≫ inclTop.map f.base ≫ eqToHom (hbaseF b).symm) :=
      heq_comp (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a)) (hbaseF a)
        (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj b))
        (eqToHom_heq3 (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a))
          (hbaseF a)
          (StacksBridge.toBigFppfProj_obj B' (⊤_ Scheme.{u}) hSB' 𝒴 (F.obj a)) (hbaseF a))
        h2a
    have h3a : HEq (inclTop.map (eqToHom (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a) ≫
            f.base ≫
            eqToHom (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b).symm))
        (eqToHom (hbaseF a) ≫ inclTop.map f.base ≫ eqToHom (hbaseF b).symm) := by
      have hmap : inclTop.map (eqToHom (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a) ≫
            f.base ≫
            eqToHom (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b).symm) =
          eqToHom (congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a)) ≫
            inclTop.map f.base ≫
            eqToHom (congrArg inclTop.obj
              (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b).symm) := by
        simp only [Functor.map_comp, eqToHom_map]
      rw [hmap]
      apply heq_comp
        ((congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a)).trans
          (hbaseF a).symm) rfl
        ((congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b)).trans
          (hbaseF b).symm)
      · exact eqToHom_heq3
          ((congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a)).trans
            (hbaseF a).symm) rfl
          (congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 a))
          (hbaseF a)
      · apply heq_comp rfl rfl
          ((congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b)).trans
            (hbaseF b).symm)
        · exact HEq.rfl
        · exact eqToHom_heq3 rfl
            ((congrArg inclTop.obj (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b)).trans
              (hbaseF b).symm)
            (congrArg inclTop.obj
              (StacksBridge.toBigFppfProj_obj B (⊤_ Scheme.{u}) hSB 𝒴 b).symm)
            (hbaseF b).symm
    have h3 : HEq ((StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ inclTop).map f)
        (eqToHom (hbaseF a) ≫ inclTop.map f.base ≫ eqToHom (hbaseF b).symm) :=
      HEq.trans (heq_of_eq (congrArg inclTop.map
        (StacksBridge.toBigFppfProj_map B (⊤_ Scheme.{u}) hSB 𝒴 f))) h3a
    exact h1.trans (h2.trans h3.symm)

  obtain ⟨Ftot, hFtot_over, hFtot_obj, hFtot_comp⟩ :=
    exists_toCatFiberedInGroupoidsFunctor_obj_eq B' (⊤_ Scheme.{u}) hSB' 𝒴
      (toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ F)
  refine ⟨Ftot, F, hFobj, hFbase, hFfiber, ?_, hFtot_comp, ?_, ?_, hFfull, hFfaithful⟩
  · calc Ftot ⋙ (toCatFiberedInGroupoids B' (⊤_ Scheme.{u}) hSB' 𝒴).val.p
        = (Ftot ⋙ toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴) ⋙
            toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴 := by
          rw [CategoryTheory.Functor.assoc, toCatFiberedInGroupoidsToObj_comp_proj]
      _ = (toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ F) ⋙
            toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴 := by rw [hFtot_comp]
      _ = toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙
            (F ⋙ toBigFppfProj B' (⊤_ Scheme.{u}) hSB' 𝒴) :=
          CategoryTheory.Functor.assoc _ _ _
      _ = toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙
            (toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒴 ⋙ inclTop) := by rw [hproj]
      _ = (toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒴).val.p ⋙ inclTop := by
          rw [← CategoryTheory.Functor.assoc, toCatFiberedInGroupoidsToObj_comp_proj]
  · haveI : (Ftot ⋙ toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴).Full := by
      rw [hFtot_comp]
      haveI := hFfull
      infer_instance
    exact Functor.Full.of_comp_faithful Ftot
      (toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴)
  · haveI : (Ftot ⋙ toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴).Faithful := by
      rw [hFtot_comp]
      haveI := hFfaithful
      infer_instance
    exact Functor.Faithful.of_comp Ftot
      (toCatFiberedInGroupoidsToObj B' (⊤_ Scheme.{u}) hSB' 𝒴)

end HodgeAtoms.Stack.StacksBridge
