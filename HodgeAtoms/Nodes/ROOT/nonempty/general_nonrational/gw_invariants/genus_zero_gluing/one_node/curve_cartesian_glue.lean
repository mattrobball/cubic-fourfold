module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_theta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.sheaf_hom_glue
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

set_option quotPrecheck false in
/-- The restriction of the total space of a family of curves to a chart of its base. -/
local notation "Chart(" A "," f ")" =>
  pullback (Over.hom (MarkedCurveFamily.space A)).hom (yoneda.map f)

/-- The sieve of a composite of two étale covers, pulled back along a map between the bases,
is a covering sieve for the fppf topology. -/
theorem cover_comp_fppf {T T' : Scheme.{u}} (t : T ⟶ T')
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T)
    (𝒰' : Scheme.Cover.{u} Scheme.etalePrecoverage T') :
    Sieve.ofArrows (fun p : 𝒰.I₀ × 𝒰'.I₀ => pullback (𝒰.f p.1 ≫ t) (𝒰'.f p.2))
      (fun p => pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2) ≫ 𝒰.f p.1) ∈
      Scheme.fppfTopology T := by
  refine Scheme.fppfTopology.transitive (cover_sieve_mem_fppf 𝒰) _ ?_
  intro Y g hg
  obtain ⟨i, h, rfl⟩ := (Sieve.mem_ofArrows_iff 𝒰.X 𝒰.f g).mp hg
  rw [Sieve.pullback_comp]
  apply Scheme.fppfTopology.pullback_stable
  have heq : (Sieve.ofArrows (fun p : 𝒰.I₀ × 𝒰'.I₀ => pullback (𝒰.f p.1 ≫ t) (𝒰'.f p.2))
        (fun p => pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2) ≫ 𝒰.f p.1)).pullback (𝒰.f i) =
      Sieve.ofArrows (fun j => pullback (𝒰.f i ≫ t) (𝒰'.f j))
        (fun j => pullback.fst (𝒰.f i ≫ t) (𝒰'.f j)) := by
    ext Z a
    simp only [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
    constructor
    · rintro ⟨p, b, hb⟩
      refine ⟨p.2, pullback.lift a (b ≫ pullback.snd (𝒰.f p.1 ≫ t) (𝒰'.f p.2)) ?_,
        (pullback.lift_fst _ _ _).symm⟩
      calc a ≫ (𝒰.f i ≫ t) = (b ≫ pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2) ≫ 𝒰.f p.1) ≫ t := by
            rw [← Category.assoc, ← hb]
        _ = b ≫ (pullback.snd (𝒰.f p.1 ≫ t) (𝒰'.f p.2) ≫ 𝒰'.f p.2) := by
            rw [Category.assoc, Category.assoc, pullback.condition]
        _ = (b ≫ pullback.snd (𝒰.f p.1 ≫ t) (𝒰'.f p.2)) ≫ 𝒰'.f p.2 := by
            rw [← Category.assoc]
    · rintro ⟨j, b, hb⟩
      exact ⟨⟨i, j⟩, b, by rw [← Category.assoc, hb]⟩
  have heq2 : Sieve.ofArrows (fun j => pullback (𝒰.f i ≫ t) (𝒰'.f j))
        (fun j => pullback.fst (𝒰.f i ≫ t) (𝒰'.f j)) =
      (Sieve.ofArrows 𝒰'.X 𝒰'.f).pullback (𝒰.f i ≫ t) := by
    ext Z a
    simp only [Sieve.pullback_apply, Sieve.mem_ofArrows_iff]
    constructor
    · rintro ⟨j, b, rfl⟩
      exact ⟨j, b ≫ pullback.snd (𝒰.f i ≫ t) (𝒰'.f j), by
        rw [Category.assoc, pullback.condition, ← Category.assoc]⟩
    · rintro ⟨j, b, hb⟩
      exact ⟨j, pullback.lift a b hb, (pullback.lift_fst _ _ _).symm⟩
  rw [heq, heq2]
  exact Scheme.fppfTopology.pullback_stable _ (cover_sieve_mem_fppf 𝒰')

/-- If the comparison map to a fibre product is an isomorphism, the square is a pullback. -/
theorem isPullback_of_isIso_lift {X Y Z P : SchemePresheaf.{u}} {θ : P ⟶ X} {π : P ⟶ Y}
    {π' : X ⟶ Z} {t : Y ⟶ Z} (w : θ ≫ π' = π ≫ t)
    (hφ : IsIso (pullback.lift θ π w)) : IsPullback θ π π' t := by
  let φ := pullback.lift θ π w
  haveI : IsIso φ := hφ
  have hφfst : φ ≫ pullback.fst π' t = θ := pullback.lift_fst _ _ _
  have hφsnd : φ ≫ pullback.snd π' t = π := pullback.lift_snd _ _ _
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => pullback.lift s.fst s.snd s.condition ≫ inv φ) ?_ ?_ ?_⟩⟩
  · intro s
    calc (pullback.lift s.fst s.snd s.condition ≫ inv φ) ≫ θ =
          pullback.lift s.fst s.snd s.condition ≫ pullback.fst π' t := by
          rw [Category.assoc, ← hφfst, ← Category.assoc (inv φ) φ (pullback.fst π' t),
            IsIso.inv_hom_id, Category.id_comp]
      _ = s.fst := pullback.lift_fst _ _ _
  · intro s
    calc (pullback.lift s.fst s.snd s.condition ≫ inv φ) ≫ π =
          pullback.lift s.fst s.snd s.condition ≫ pullback.snd π' t := by
          rw [Category.assoc, ← hφsnd, ← Category.assoc (inv φ) φ (pullback.snd π' t),
            IsIso.inv_hom_id, Category.id_comp]
      _ = s.snd := pullback.lift_snd _ _ _
  · intro s m hm1 hm2
    have hmφ : m ≫ φ = pullback.lift s.fst s.snd s.condition := by
      apply pullback.hom_ext
      · rw [Category.assoc, hφfst, hm1, pullback.lift_fst]
      · rw [Category.assoc, hφsnd, hm2, pullback.lift_snd]
    calc m = (m ≫ φ) ≫ inv φ := by
          rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = pullback.lift s.fst s.snd s.condition ≫ inv φ := by rw [hmφ]

/-- The chart restriction of a map to a fibre product is an isomorphism when the induced map
on scheme charts is an isomorphism and pasting identifications are given. -/
theorem pullback_lift_isIso_of_chart_iso {T T' W : Scheme.{u}} (t : T ⟶ T') (w : W ⟶ T)
    (w' : W ⟶ T') (hw : w ≫ t = w') {X X' PB : SchemePresheaf.{u}}
    {π : X ⟶ yoneda.obj T} {π' : X' ⟶ yoneda.obj T'} {θ : X ⟶ X'}
    {fstPB : PB ⟶ X'} {sndPB : PB ⟶ yoneda.obj T} {φ : X ⟶ PB}
    (hφfst : φ ≫ fstPB = θ) (hφsnd : φ ≫ sndPB = π)
    (φchart : pullback π (yoneda.map w) ⟶ pullback sndPB (yoneda.map w))
    (hφchartfst : φchart ≫ pullback.fst sndPB (yoneda.map w) =
      pullback.fst π (yoneda.map w) ≫ φ)
    (hφchartsnd : φchart ≫ pullback.snd sndPB (yoneda.map w) =
      pullback.snd π (yoneda.map w))
    (eW : pullback π' (yoneda.map w') ≅ pullback sndPB (yoneda.map w))
    (hinvfstW : eW.inv ≫ pullback.fst π' (yoneda.map w') =
      pullback.fst sndPB (yoneda.map w) ≫ fstPB)
    (hinvsndW : eW.inv ≫ pullback.snd π' (yoneda.map w') =
      pullback.snd sndPB (yoneda.map w))
    {Ptot P'tot : Scheme.{u}} (cW : pullback π (yoneda.map w) ≅ yoneda.obj Ptot)
    (c'W : pullback π' (yoneda.map w') ≅ yoneda.obj P'tot) (eθW : Ptot ≅ P'tot)
    (θchartW : pullback π (yoneda.map w) ⟶ pullback π' (yoneda.map w'))
    (hθfstW : θchartW ≫ pullback.fst π' (yoneda.map w') =
      pullback.fst π (yoneda.map w) ≫ θ)
    (hθsndW : θchartW ≫ pullback.snd π' (yoneda.map w') =
      pullback.snd π (yoneda.map w))
    (htransW : yoneda.map eθW.hom = cW.inv ≫ θchartW ≫ c'W.hom) :
    IsIso φchart := by
  have hφeW : φchart ≫ eW.inv = θchartW := by
    apply pullback.hom_ext
    · calc (φchart ≫ eW.inv) ≫ pullback.fst π' (yoneda.map w')
          = pullback.fst π (yoneda.map w) ≫ θ := by
            rw [Category.assoc, hinvfstW, ← Category.assoc, hφchartfst, Category.assoc, hφfst]
        _ = θchartW ≫ pullback.fst π' (yoneda.map w') := hθfstW.symm
    · calc (φchart ≫ eW.inv) ≫ pullback.snd π' (yoneda.map w')
          = pullback.snd π (yoneda.map w) := by
            rw [Category.assoc, hinvsndW, hφchartsnd]
        _ = θchartW ≫ pullback.snd π' (yoneda.map w') := hθsndW.symm
  have hθchart_eq : θchartW = cW.hom ≫ yoneda.map eθW.hom ≫ c'W.inv := by
    calc θchartW = cW.hom ≫ ((cW.inv ≫ θchartW ≫ c'W.hom) ≫ c'W.inv) := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id,
            Category.id_comp]
      _ = cW.hom ≫ yoneda.map eθW.hom ≫ c'W.inv := by rw [← htransW]
  haveI : IsIso θchartW := by rw [hθchart_eq]; infer_instance
  have hφeq : φchart = θchartW ≫ eW.hom := by
    calc φchart = (φchart ≫ eW.inv) ≫ eW.hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = θchartW ≫ eW.hom := by rw [hφeW]
  rw [hφeq]; infer_instance

/-- Compatibility of the local inverse maps on overlaps: both sides restrict to the inverse
of the chart restriction of the comparison map over an arbitrary scheme mapping to two
cover members. -/
theorem chart_compat_step {ι : Type u} {T : Scheme.{u}} {X PB : SchemePresheaf.{u}}
    {π : X ⟶ yoneda.obj T} {sndPB : PB ⟶ yoneda.obj T} {φ0 : X ⟶ PB}
    (φchart : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      pullback π (yoneda.map w) ⟶ pullback sndPB (yoneda.map w))
    (hφchartfst : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      φchart w ≫ pullback.fst sndPB (yoneda.map w) = pullback.fst π (yoneda.map w) ≫ φ0)
    (hφchartsnd : ∀ {W : Scheme.{u}} (w : W ⟶ T),
      φchart w ≫ pullback.snd sndPB (yoneda.map w) = pullback.snd π (yoneda.map w))
    (U : ι → Scheme.{u}) (f : ∀ p, U p ⟶ T)
    (ψchart : ∀ p, pullback sndPB (yoneda.map (f p)) ⟶ pullback π (yoneda.map (f p)))
    (hψφ : ∀ p, φchart (f p) ≫ ψchart p = 𝟙 _)
    {W : Scheme.{u}} (q : W ⟶ T) (hφqiso : IsIso (φchart q)) {i : ι} (g : W ⟶ U i)
    (hg : g ≫ f i = q)
    (Lg : pullback sndPB (yoneda.map q) ⟶ pullback sndPB (yoneda.map (f i)))
    (hLg1 : Lg ≫ pullback.fst sndPB (yoneda.map (f i)) = pullback.fst sndPB (yoneda.map q))
    (hLg2 : Lg ≫ pullback.snd sndPB (yoneda.map (f i)) =
      pullback.snd sndPB (yoneda.map q) ≫ yoneda.map g) :
    Lg ≫ ψchart i ≫ pullback.fst π (yoneda.map (f i)) =
      inv (φchart q) ≫ pullback.fst π (yoneda.map q) := by
  haveI : IsIso (φchart q) := hφqiso
  let LgA : pullback π (yoneda.map q) ⟶ pullback π (yoneda.map (f i)) :=
    pullback.lift (pullback.fst π (yoneda.map q))
      (pullback.snd π (yoneda.map q) ≫ yoneda.map g)
      (by rw [pullback.condition, ← hg, CategoryTheory.Functor.map_comp, Category.assoc])
  have hLgA1 : LgA ≫ pullback.fst π (yoneda.map (f i)) = pullback.fst π (yoneda.map q) :=
    pullback.lift_fst _ _ _
  have hLgA2 : LgA ≫ pullback.snd π (yoneda.map (f i)) =
      pullback.snd π (yoneda.map q) ≫ yoneda.map g := pullback.lift_snd _ _ _
  have hφLg : φchart q ≫ Lg = LgA ≫ φchart (f i) := by
    apply pullback.hom_ext
    · calc (φchart q ≫ Lg) ≫ pullback.fst sndPB (yoneda.map (f i))
          = pullback.fst π (yoneda.map q) ≫ φ0 := by
            rw [Category.assoc, hLg1, hφchartfst]
        _ = (LgA ≫ φchart (f i)) ≫ pullback.fst sndPB (yoneda.map (f i)) := by
            rw [Category.assoc, hφchartfst,
              ← Category.assoc LgA (pullback.fst π (yoneda.map (f i))) φ0, hLgA1]
    · calc (φchart q ≫ Lg) ≫ pullback.snd sndPB (yoneda.map (f i))
          = pullback.snd π (yoneda.map q) ≫ yoneda.map g := by
            rw [Category.assoc, hLg2,
              ← Category.assoc (φchart q) (pullback.snd sndPB (yoneda.map q)) (yoneda.map g),
              hφchartsnd]
        _ = (LgA ≫ φchart (f i)) ≫ pullback.snd sndPB (yoneda.map (f i)) := by
            rw [Category.assoc, hφchartsnd, hLgA2]
  have hLg_eq : Lg = inv (φchart q) ≫ LgA ≫ φchart (f i) := by
    calc Lg = (inv (φchart q) ≫ φchart q) ≫ Lg := by
          rw [IsIso.inv_hom_id, Category.id_comp]
      _ = inv (φchart q) ≫ LgA ≫ φchart (f i) := by rw [Category.assoc, hφLg]
  calc Lg ≫ ψchart i ≫ pullback.fst π (yoneda.map (f i))
      = inv (φchart q) ≫ LgA ≫ φchart (f i) ≫ ψchart i ≫
          pullback.fst π (yoneda.map (f i)) := by rw [hLg_eq]; simp only [Category.assoc]
    _ = inv (φchart q) ≫ LgA ≫ pullback.fst π (yoneda.map (f i)) := by
        rw [← Category.assoc (φchart (f i)) (ψchart i) (pullback.fst π (yoneda.map (f i))),
          hψφ i, Category.id_comp]
    _ = inv (φchart q) ≫ pullback.fst π (yoneda.map q) := by rw [hLgA1]

end HodgeAtoms
