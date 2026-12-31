module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.slice_pullback_free
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.kernel_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.extension_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.chern.finite_frames
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
  {φ : Sheaf.RingedToposMorphism R T} {U : C} {V : D}
  [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  {chartMap : φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
    (presheafToSheaf K (Type w)).obj (yoneda.obj V)}


theorem pullback_chart_cofan (dat : ChartSliceData R T φ U V chartMap)
    (M : SheafOfModules.{w} (ringCatSheaf R)) {r : ℕ}
    (ι : Fin r → (SheafOfModules.unit ((ringCatSheaf R).over U) ⟶ M.over U))
    (hι : IsColimit (Cofan.mk _ ι)) :
    ∃ κ : Fin r → (SheafOfModules.unit ((ringCatSheaf T).over V) ⟶
      ((Sheaf.modulePullback R T φ).obj M).over V), Nonempty (IsColimit (Cofan.mk _ κ)) := by
  let e : SheafOfModules.free (R := (ringCatSheaf R).over U) (ULift.{w} (Fin r)) ≅ M.over U :=
    Sigma.whiskerEquiv (g := fun _ : Fin r => SheafOfModules.unit ((ringCatSheaf R).over U))
      Equiv.ulift (fun _ => Iso.refl _) ≪≫ colimit.isoColimitCocone ⟨_, hι⟩
  obtain ⟨d⟩ := dat.modulePullback_over_iso_free (M := M) e.symm
  let f := fun _ : Fin r => SheafOfModules.unit ((ringCatSheaf T).over V)
  let i : (∐ f) ≅ ((Sheaf.modulePullback R T φ).obj M).over V :=
    (Sigma.whiskerEquiv (g := f) Equiv.ulift (fun _ => Iso.refl _)).symm ≪≫ d.symm
  exact ⟨fun k => Sigma.ι f k ≫ i.hom,
    ⟨IsColimit.ofIsoColimit (coproductIsCoproduct _) (Cocone.ext i (fun _ => rfl))⟩⟩
end

open Stacks.SheafOfModules (isColimitCofanOver)

theorem chartFrames_rankData_iff {B C D : Type w} [SmallCategory B] [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget CommRingCat.{w})] [K.HasSheafCompose (forget CommRingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Z : C, HasSheafify (J.over Z) AddCommGrpCat.{w}]
    [∀ Z : C, (J.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ Z : D, HasSheafify (K.over Z) AddCommGrpCat.{w}]
    [∀ Z : D, (K.over Z).WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}
    (p : B ⥤ C) (q : B ⥤ D) [p.IsCoverDense J]
    (cover : ∀ {I : Type w} (X : I → B), (J.CoversTop fun i => p.obj (X i)) →
      K.CoversTop fun i => q.obj (X i))
    (nz : ∀ X, Nontrivial (R.obj.obj (op (p.obj X))) → Nontrivial (T.obj.obj (op (q.obj X))))
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf T))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M)
    (pull : ∀ X (n : ℕ) (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over (p.obj X)) ⟶
        M.over (p.obj X))), IsColimit (Cofan.mk _ ι) →
      ∃ κ : Fin n → (SheafOfModules.unit ((ringCatSheaf T).over (q.obj X)) ⟶ N.over (q.obj X)),
        Nonempty (IsColimit (Cofan.mk _ κ))) (r : ℕ) :
    (∃ s : M.LocalGeneratorsData.{w}, s.IsLocallyFreeData ∧ ∀ i, Nonempty ((s.generators i).I ≃ Fin r)) ↔
    (∃ s : N.LocalGeneratorsData.{w}, s.IsLocallyFreeData ∧ ∀ i, Nonempty ((s.generators i).I ≃ Fin r)) := by
  constructor
  · rintro ⟨s, hs, hr⟩
    let I := { X : B // ∃ ι : Fin r → (SheafOfModules.unit ((ringCatSheaf R).over (p.obj X)) ⟶
      M.over (p.obj X)), Nonempty (IsColimit (Cofan.mk _ ι)) }
    have hc : J.CoversTop fun i : I => p.obj i.val := by
      intro U
      obtain ⟨L, V, f, hf, hV⟩ := exists_cover_isColimitCofan_unit_of_frames M s hs hr U
      apply J.transitive hf
      intro Y a ha
      obtain ⟨i, b, -⟩ := Sieve.ofArrows.exists ha
      obtain ⟨ι, ⟨hi⟩⟩ := hV i
      refine J.superset_covering ?_ (Functor.IsCoverDense.is_cover (G := p) Y)
      rintro Z g ⟨⟨X, k, l, -⟩⟩
      exact ⟨⟨X, _, ⟨isColimitCofanOver M (l ≫ b) ι hi⟩⟩, ⟨k⟩⟩
    have hc' := cover (fun i : I => i.val) hc
    apply exists_frames_of_cover_isColimitCofan_unit
    intro U
    let L := Σ Z : D, { g : Z ⟶ U // Sieve.ofObjects (fun i : I => q.obj i.val) U g }
    refine ⟨L, fun x => x.1, fun x => x.2.1, K.superset_covering
      (fun Z g hg => Sieve.ofArrows_mk (fun x : L => x.1) (fun x => x.2.1) ⟨Z, g, hg⟩) (hc' U), ?_⟩
    rintro ⟨Z, g, ⟨⟨X, ι, ⟨hi⟩⟩, ⟨a⟩⟩⟩
    obtain ⟨κ, ⟨hk⟩⟩ := pull X r ι hi
    exact ⟨_, ⟨isColimitCofanOver N a κ hk⟩⟩
  rintro ⟨s, hs, hr⟩
  apply exists_frames_of_cover_isColimitCofan_unit
  intro U
  obtain ⟨L, V, f, hf, hV⟩ := exists_cover_isColimitCofan_of_isFiniteLocallyFree (R := R) M hM U
  refine ⟨L, V, f, hf, fun i => ?_⟩
  obtain ⟨n, ι, ⟨hi⟩⟩ := hV i
  by_cases h : Subsingleton (R.obj.obj (op (V i)))
  · have : Subsingleton ((ringCatSheaf R).obj.obj (op (V i))) := h
    have hz (W : (Over (V i))ᵒᵖ) : Subsingleton (((ringCatSheaf R).over (V i)).obj.obj W) :=
      ((ringCatSheaf R).obj.map W.unop.hom.op).hom.codomain_trivial
    have hm := TauCeti.SheafOfModules.isZero_of_forall_subsingleton hz (M.over (V i))
    have hu := TauCeti.SheafOfModules.isZero_of_forall_subsingleton hz
      (SheafOfModules.unit ((ringCatSheaf R).over (V i)))
    exact ⟨fun _ => 0, ⟨Cofan.IsColimit.mk _ (fun _ => 0)
      (fun _ _ => hu.eq_of_src _ _) (fun _ _ _ => hm.eq_of_src _ _)⟩⟩
  have := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨Z, g, ⟨⟨X, k, l, -⟩⟩, hZ⟩ := exists_nontrivial_of_sieve R _
    (Functor.IsCoverDense.is_cover (G := p) (V i))
  have hX : Nontrivial (R.obj.obj (op (p.obj X))) := by
    by_contra! h'
    have := (R.obj.map k.op).hom.codomain_trivial
    exact not_nontrivial _ hZ
  have := nz X hX
  obtain ⟨κ, ⟨hk⟩⟩ := pull X n _ (isColimitCofanOver M l ι hi)
  have he := frameSize_of_rankData (R := T) N _ s hs hr κ hk
  subst n
  exact ⟨ι, ⟨hi⟩⟩

end HodgeAtoms.Stack
