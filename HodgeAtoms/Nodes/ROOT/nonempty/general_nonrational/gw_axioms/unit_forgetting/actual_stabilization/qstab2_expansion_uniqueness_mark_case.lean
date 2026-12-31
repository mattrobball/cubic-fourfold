module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

set_option quotPrecheck false in
local notation "tp[" O "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι O) O ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self O).symm))

theorem app_eq_zero_of_eq {S Y : Scheme.{u}} {g g' : S ⟶ Y} (e : g = g') {V : Y.Opens}
    {a : Γ(Y, V)} (h : g.app V a = 0) : g'.app V a = 0 := by
  subst e
  exact h

/-- A linear relation of a function off the marking restricts to smaller opens of the base. -/
theorem relation_restrict {Y X : Scheme.{u}} {r : X ⟶ Y} {Um : X.Opens}
    {V W : Y.Opens} (h : W ≤ V) (hm : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um)
    (k : Γ(X, r ⁻¹ᵁ V ⊓ Um)) (a c : Γ(Y, V))
    (hac : pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a * k =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c) :
    pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] (res[Y, h] a) * res[X, hm] k =
      pb[r, W, r ⁻¹ᵁ W ⊓ Um, inf_le_left] (res[Y, h] c) := by
  have := congrArg (res[X, hm]) hac
  rw [map_mul, functionRestrict_appLE, functionRestrict_appLE] at this
  rw [appLE_functionRestrict, appLE_functionRestrict]
  exact this

/-- Vanishing along a second marking restricts to smaller opens of the base. -/
theorem vanish_restrict {S Y X : Scheme.{u}} {r : X ⟶ Y} {x : S ⟶ X} {Um : X.Opens}
    (hxUm : ∀ s, x s ∈ Um) {V W : Y.Opens} (h : W ≤ V)
    (hm : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um) (k : Γ(X, r ⁻¹ᵁ V ⊓ Um))
    (hk : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e k = 0)
    (e : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um)) :
    x.appLE (r ⁻¹ᵁ W ⊓ Um) ((x ≫ r) ⁻¹ᵁ W) e (res[X, hm] k) = 0 := by
  have e0 : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) := fun s hs => ⟨hs, hxUm s⟩
  have hWV : (x ≫ r) ⁻¹ᵁ W ≤ (x ≫ r) ⁻¹ᵁ V := (x ≫ r).preimage_mono h
  change pb[x, r ⁻¹ᵁ W ⊓ Um, (x ≫ r) ⁻¹ᵁ W, e] (res[X, hm] k) = 0
  rw [appLE_functionRestrict, ← functionRestrict_appLE x e0 hWV]
  change res[S, hWV] (x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e0 k) = 0
  rw [hk e0, map_zero]

namespace PoleData

variable {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens}
  {r' : X' ⟶ Y} {p' : S ⟶ X'} {Um' : X'.Opens} {V : Y.Opens}

/-- Two morphisms into the source of a pole chart, landing off the marking over the base, which
agree over the target and both annihilate the pole function, are equal. -/
theorem hom_eq_of_appLE_h_eq_zero [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    [IsAffineHom (Um.ι ≫ r)] (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    {Z : Scheme.{u}} (m₁ m₂ : Z ⟶ X) (h₁ : ⊤ ≤ m₁ ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um))
    (h₂ : ⊤ ≤ m₂ ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um)) (hm : m₁ ≫ r = m₂ ≫ r)
    (hh₁ : pb[m₁, r ⁻¹ᵁ V ⊓ Um, ⊤, h₁] D.h = 0)
    (hh₂ : pb[m₂, r ⁻¹ᵁ V ⊓ Um, ⊤, h₂] D.h = 0) : m₁ = m₂ := by
  set U := r ⁻¹ᵁ V ⊓ Um with hUdef
  have : IsAffine U.toScheme := PoleData.isAffineOpen_compl hV
  have hrange : ∀ (m : Z ⟶ X), ⊤ ≤ m ⁻¹ᵁ U → Set.range m ⊆ Set.range U.ι := by
    rintro m h _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact h (show z ∈ (⊤ : Z.Opens) from trivial)
  set n₁ := IsOpenImmersion.lift U.ι m₁ (hrange m₁ h₁) with hn₁
  set n₂ := IsOpenImmersion.lift U.ι m₂ (hrange m₂ h₂) with hn₂
  have f₁ : n₁ ≫ U.ι = m₁ := IsOpenImmersion.lift_fac _ _ _
  have f₂ : n₂ ≫ U.ι = m₂ := IsOpenImmersion.lift_fac _ _ _
  have key : ∀ (n : Z ⟶ U.toScheme) (m : Z ⟶ X) (f : n ≫ U.ι = m) (h : ⊤ ≤ m ⁻¹ᵁ U)
      (s : Γ(X, U)), pb[n, ⊤, ⊤, le_top] (tp[U] s) = pb[m, U, ⊤, h] s := by
    intro n m f h s
    subst f
    exact (comp_appLE_top n U.ι (le_of_eq (Scheme.Opens.ι_preimage_self U).symm) h s).symm
  have hmr : ∀ (m : Z ⟶ X) (h : ⊤ ≤ m ⁻¹ᵁ U) (hh : pb[m, U, ⊤, h] D.h = 0)
      (P : Polynomial Γ(Y, V)) (hV' : ⊤ ≤ (m ≫ r) ⁻¹ᵁ V),
      pb[m, U, ⊤, h] (P.eval₂ pb[r, V, U, inf_le_left] D.h) =
        pb[m ≫ r, V, ⊤, hV'] (P.coeff 0) := by
    intro m h hh P hV'
    rw [hom_eval₂, hh, eval₂_at_zero]
    have h3 : r.appLE V U inf_le_left ≫ m.appLE U ⊤ h = (m ≫ r).appLE V ⊤ hV' :=
      Scheme.Hom.appLE_comp_appLE m r V U ⊤ inf_le_left h
    exact congrArg (fun φ => φ.hom (P.coeff 0)) h3
  have hV₁ : ⊤ ≤ (m₁ ≫ r) ⁻¹ᵁ V := fun z _ =>
    (h₁ (show z ∈ (⊤ : Z.Opens) from trivial)).1
  have hV₂ : ⊤ ≤ (m₂ ≫ r) ⁻¹ᵁ V := fun z _ =>
    (h₂ (show z ∈ (⊤ : Z.Opens) from trivial)).1
  have hn : n₁ = n₂ := by
    apply ext_of_isAffine
    ext t
    obtain ⟨s, rfl⟩ := (opens_appLE_top_bijective U).2 t
    obtain ⟨P, rfl⟩ := D.exists_eval_h hUm hr hV s
    have htop : ∀ n : Z ⟶ U.toScheme, n.appTop = n.appLE ⊤ ⊤ le_top := by
      intro n
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [htop, htop]
    change pb[n₁, ⊤, ⊤, le_top] (tp[U] (P.eval₂ pb[r, V, U, inf_le_left] D.h)) =
      pb[n₂, ⊤, ⊤, le_top] (tp[U] (P.eval₂ pb[r, V, U, inf_le_left] D.h))
    rw [key n₁ m₁ f₁ h₁, key n₂ m₂ f₂ h₂, hmr m₁ h₁ hh₁ P hV₁, hmr m₂ h₂ hh₂ P hV₂,
      appLE_top_congr hm hV₁ hV₂]
  rw [← f₁, ← f₂, hn]

/-- An isomorphism of two pole charts over the target which carries one pole function to the
other also carries a second marking on the zero locus of the first to the corresponding one. -/
theorem marking_comp_iso_eq [IsClosedImmersion p'] [IsClosedImmersion (p' ≫ r')]
    [IsAffineHom (Um'.ι ≫ r')] {W : Y.Opens} (E : PoleData r p Um W)
    (E' : PoleData r' p' Um' W) (hW : IsAffineOpen W)
    (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p') (hr' : ∀ O : Y.Opens, IsIso (r'.app O))
    (e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme) (he : e.hom ≫ (r' ∣_ W) = (r ∣_ W))
    (heh : ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫
        e.hom ≫ (r' ⁻¹ᵁ W).ι) ⁻¹ᵁ (r' ⁻¹ᵁ W ⊓ Um'),
      pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι,
        r' ⁻¹ᵁ W ⊓ Um', ⊤, h] E'.h = tp[r ⁻¹ᵁ W ⊓ Um] E.h)
    (x : S ⟶ X) (x' : S ⟶ X') (hxx : x ≫ r = x' ≫ r')
    (hxUm : ∀ s, x s ∈ Um) (hxUm' : ∀ s, x' s ∈ Um')
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um),
      x.appLE (r ⁻¹ᵁ W ⊓ Um) ((x ≫ r) ⁻¹ᵁ W) e E.h = 0)
    (hx' : ∀ e : (x' ≫ r') ⁻¹ᵁ W ≤ x' ⁻¹ᵁ (r' ⁻¹ᵁ W ⊓ Um'),
      x'.appLE (r' ⁻¹ᵁ W ⊓ Um') ((x' ≫ r') ⁻¹ᵁ W) e E'.h = 0)
    ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (α : Z ⟶ (r ⁻¹ᵁ W).toScheme)
    (hα : α ≫ (r ⁻¹ᵁ W).ι = z ≫ x) : α ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ x' := by
  obtain ⟨h, heh⟩ := heh
  have hαx : ∀ t : Z, (r ⁻¹ᵁ W).ι (α t) = x (z t) := by
    intro t
    change (α ≫ (r ⁻¹ᵁ W).ι) t = (z ≫ x) t
    rw [hα]
  have hUW : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W := inf_le_left
  have hrange : Set.range (α ≫ (r ⁻¹ᵁ W).ι) ⊆ Set.range (r ⁻¹ᵁ W ⊓ Um).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨(α t).2, ?_⟩
    change (r ⁻¹ᵁ W).ι (α t) ∈ Um
    rw [hαx]
    exact hxUm _
  obtain ⟨αU, hfac⟩ : ∃ αU : Z ⟶ (r ⁻¹ᵁ W ⊓ Um).toScheme,
      αU ≫ (r ⁻¹ᵁ W ⊓ Um).ι = α ≫ (r ⁻¹ᵁ W).ι :=
    ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hαfac : αU ≫ X.homOfLE hUW = α := by
    rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, X.homOfLE_ι]
    exact hfac
  have hm1 : α ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι =
      αU ≫ (X.homOfLE (inf_le_left : r ⁻¹ᵁ W ⊓ Um ≤ r ⁻¹ᵁ W) ≫
        e.hom ≫ (r' ⁻¹ᵁ W).ι) := by
    rw [← Category.assoc αU, hαfac]
  have h₁ : ⊤ ≤ (α ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι) ⁻¹ᵁ (r' ⁻¹ᵁ W ⊓ Um') := by
    rw [hm1]
    intro t _
    exact h (show αU t ∈ (⊤ : (r ⁻¹ᵁ W ⊓ Um).toScheme.Opens) from trivial)
  have h₂ : ⊤ ≤ (z ≫ x') ⁻¹ᵁ (r' ⁻¹ᵁ W ⊓ Um') := by
    intro t _
    refine ⟨?_, hxUm' _⟩
    have h3 : r' (x' (z t)) = r (x (z t)) := by
      change (x' ≫ r') (z t) = (x ≫ r) (z t)
      rw [hxx]
    change r' (x' (z t)) ∈ W
    rw [h3, ← hαx t]
    exact (α t).2
  have hzU : ⊤ ≤ (z ≫ x) ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um) := by
    intro t _
    refine ⟨?_, hxUm _⟩
    change r (x (z t)) ∈ W
    rw [← hαx t]
    exact (α t).2
  have hover : (α ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι) ≫ r' = (z ≫ x') ≫ r' := by
    have h0 : e.hom ≫ (r' ⁻¹ᵁ W).ι ≫ r' = (r ⁻¹ᵁ W).ι ≫ r := by
      rw [← morphismRestrict_ι, ← Category.assoc, he, morphismRestrict_ι]
    rw [Category.assoc, Category.assoc, h0, ← Category.assoc, hα, Category.assoc,
      Category.assoc, hxx]
  refine E'.hom_eq_of_appLE_h_eq_zero hW hUm' hr' _ _ h₁ h₂ hover ?_ ?_
  · have s1 : pb[α ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι, r' ⁻¹ᵁ W ⊓ Um', ⊤, h₁] E'.h =
        pb[αU, ⊤, ⊤, le_top] (tp[r ⁻¹ᵁ W ⊓ Um] E.h) := by
      rw [appLE_top_congr hm1 h₁ (hm1 ▸ h₁), comp_appLE_top αU _ h, heh]
    have s2 : pb[αU, ⊤, ⊤, le_top] (tp[r ⁻¹ᵁ W ⊓ Um] E.h) =
        pb[z ≫ x, r ⁻¹ᵁ W ⊓ Um, ⊤, hzU] E.h := by
      have hfac' : αU ≫ (r ⁻¹ᵁ W ⊓ Um).ι = z ≫ x := hfac.trans hα
      rw [← comp_appLE_top αU (r ⁻¹ᵁ W ⊓ Um).ι
        (le_of_eq (Scheme.Opens.ι_preimage_self (r ⁻¹ᵁ W ⊓ Um)).symm) (hfac' ▸ hzU),
        appLE_top_congr hfac' (hfac' ▸ hzU) hzU]
    rw [s1, s2]
    have hxU : (x ≫ r) ⁻¹ᵁ W ≤ x ⁻¹ᵁ (r ⁻¹ᵁ W ⊓ Um) := fun t ht => ⟨ht, hxUm t⟩
    have hzW : ⊤ ≤ z ⁻¹ᵁ ((x ≫ r) ⁻¹ᵁ W) := fun t _ =>
      (hzU (show t ∈ (⊤ : Z.Opens) from trivial)).1
    have h4 : x.appLE (r ⁻¹ᵁ W ⊓ Um) ((x ≫ r) ⁻¹ᵁ W) hxU ≫
        z.appLE ((x ≫ r) ⁻¹ᵁ W) ⊤ hzW = (z ≫ x).appLE (r ⁻¹ᵁ W ⊓ Um) ⊤ hzU :=
      Scheme.Hom.appLE_comp_appLE z x _ _ ⊤ hxU hzW
    rw [← h4, CommRingCat.comp_apply, hx hxU, map_zero]
  · have hxU : (x' ≫ r') ⁻¹ᵁ W ≤ x' ⁻¹ᵁ (r' ⁻¹ᵁ W ⊓ Um') := fun t ht => ⟨ht, hxUm' t⟩
    have hzW : ⊤ ≤ z ⁻¹ᵁ ((x' ≫ r') ⁻¹ᵁ W) := fun t _ =>
      (h₂ (show t ∈ (⊤ : Z.Opens) from trivial)).1
    have h4 : x'.appLE (r' ⁻¹ᵁ W ⊓ Um') ((x' ≫ r') ⁻¹ᵁ W) hxU ≫
        z.appLE ((x' ≫ r') ⁻¹ᵁ W) ⊤ hzW = (z ≫ x').appLE (r' ⁻¹ᵁ W ⊓ Um') ⊤ h₂ :=
      Scheme.Hom.appLE_comp_appLE z x' _ _ ⊤ hxU hzW
    rw [← h4, CommRingCat.comp_apply, hx' hxU, map_zero]

/-- **The mark case.** Two pole charts over `V` for contractions with the same target, whose
functions vanish on a second marking with the same image in the target: near every point where
that image meets the image of the first marking, the two sources are isomorphic over the
target, compatibly with both markings. -/
theorem exists_iso_of_mark [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    [IsProper r'] (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (hr' : ∀ W : Y.Opens, IsIso (r'.app W))
    (hpp : p ≫ r = p' ≫ r')
    (x : S ⟶ X) (x' : S ⟶ X') [IsClosedImmersion x] [IsClosedImmersion x']
    [IsClosedImmersion (x ≫ r)] (hxx : x ≫ r = x' ≫ r')
    (hxUm : ∀ s, x s ∈ Um) (hxUm' : ∀ s, x' s ∈ Um')
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D.h = 0)
    (hx' : ∀ e : (x' ≫ r') ⁻¹ᵁ V ≤ x' ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um'),
      x'.appLE (r' ⁻¹ᵁ V ⊓ Um') ((x' ≫ r') ⁻¹ᵁ V) e D'.h = 0)
    (hprin : ∀ z : X, ∃ N : X.affineOpens, z ∈ N.1 ∧ ∃ e, x.ker.ideal N = Ideal.span {e})
    (hprin' : ∀ z : X', ∃ N : X'.affineOpens, z ∈ N.1 ∧ ∃ e, x'.ker.ideal N = Ideal.span {e})
    (g : Γ(Y, V)) (hg : (x ≫ r).ker.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hreg : g ∈ nonZeroDivisors Γ(Y, V))
    (s₀ s₁ : S) (hs : r (x s₀) = r (p s₁)) (hsV : r (x s₀) ∈ V) :
    ∃ W : Y.Opens, W ≤ V ∧ IsAffineOpen W ∧ r (x s₀) ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = (r ∣_ W) ∧
        (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ p → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ p') ∧
        ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ x → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ x' := by
  have : IsClosedImmersion (x' ≫ r') := hxx ▸ inferInstance
  have : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  have hg' : (x' ≫ r').ker.ideal ⟨V, hV⟩ = Ideal.span {g} := by
    rw [← hxx]
    exact hg
  have hy : r' (x' s₀) = r (x s₀) := by
    change (x' ≫ r') s₀ = (x ≫ r) s₀
    rw [hxx]
  have hs' : r' (x' s₀) = r' (p' s₁) := by
    rw [hy, hs]
    change (p ≫ r) s₁ = (p' ≫ r') s₁
    rw [hpp]
  obtain ⟨f0, w, hf0, hrel0, hyw⟩ := D.exists_relation_isUnit_of_mark hV hUm hr x hxUm hx
    hprin g hg hreg s₀ s₁ hs hsV
  obtain ⟨f1, w', hf1, hrel1, hyw'⟩ := D'.exists_relation_isUnit_of_mark hV hUm' hr' x' hxUm'
    hx' hprin' g hg' hreg s₀ s₁ hs' (hy.symm ▸ hsV)
  rw [hy] at hyw'
  obtain ⟨c0, hc0⟩ := D'.exists_relation hUm' hr' f0 (app_eq_zero_of_eq hpp hf0)
  have hc0g : c0 ∈ Ideal.span {g} := by
    rw [← hg', Scheme.Hom.ker_apply]
    exact D'.app_relation_eq_zero_of_marking x' hxUm' hx' f0 c0 hc0
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp hc0g
  obtain ⟨c1, hc1⟩ := D.exists_relation hUm hr f1 (app_eq_zero_of_eq hpp.symm hf1)
  have hc1g : c1 ∈ Ideal.span {g} := by
    rw [← hg, Scheme.Hom.ker_apply]
    exact D.app_relation_eq_zero_of_marking x hxUm hx f1 c1 hc1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hc1g
  have hinj : ∀ m n : Γ(Y, V), pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] m =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (D.eq_zero_of_appLE_eq_zero hr _ (by rw [map_sub, h, sub_self]))
  have hinj' : ∀ m n : Γ(Y, V), pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] m =
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (D'.eq_zero_of_appLE_eq_zero hr' _ (by rw [map_sub, h, sub_self]))
  have e1 : f0 * (a * g) = f1 * (w * g) := hinj _ _ (by
    rw [map_mul (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left]) f0,
      map_mul (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left]) f1, ← hc1, ← hrel0]
    ring)
  have e2 : f1 * (b * g) = f0 * (w' * g) := hinj' _ _ (by
    rw [map_mul (pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left]) f1,
      map_mul (pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left]) f0, ← hc0, ← hrel1]
    ring)
  have e3 : f0 * a = f1 * w := sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hreg _
    (by linear_combination e1))
  have e4 : f1 * b = f0 * w' := sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hreg _
    (by linear_combination e2))
  have e5 : f1 * (w * w' - a * b) = 0 := by
    linear_combination -w' * e3 - a * e4
  have e6 : (w * w' - a * b) * (w' * g) = 0 := hinj' _ _ (by
    rw [map_mul, ← hrel1, ← mul_assoc, ← map_mul, mul_comm (w * w' - a * b), e5, map_zero,
      zero_mul])
  have e7 : (w * w' - a * b) * w' = 0 :=
    mem_nonZeroDivisors_iff_right.mp hreg _ (by rw [mul_assoc]; exact e6)
  have hyb : r (x s₀) ∈ Y.basicOpen b := by
    have h1 : r (x s₀) ∈ Y.basicOpen (w * w' * w') := by
      rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul]
      exact ⟨⟨hyw, hyw'⟩, hyw'⟩
    have h2 : w * w' * w' = a * b * w' := by linear_combination e7
    rw [h2, Scheme.basicOpen_mul, Scheme.basicOpen_mul] at h1
    exact h1.1.2
  have hWV : Y.basicOpen (w * b) ≤ V := Y.basicOpen_le (w * b)
  have hW : IsAffineOpen (Y.basicOpen (w * b)) := hV.basicOpen (w * b)
  have hyW : r (x s₀) ∈ Y.basicOpen (w * b) := by
    rw [Scheme.basicOpen_mul]
    exact ⟨hyw, hyb⟩
  obtain ⟨E, hE⟩ := D.exists_restrict_basicOpen (w * b)
  obtain ⟨E1, hE1⟩ := D'.exists_restrict_basicOpen (w * b)
  have hunit : IsUnit (res[Y, hWV] (w * b)) :=
    Y.toRingedSpace.isUnit_res_basicOpen (w * b)
  rw [map_mul] at hunit
  have hwU : IsUnit (res[Y, hWV] w) := isUnit_of_mul_isUnit_left hunit
  have hbU : IsUnit (res[Y, hWV] b) := isUnit_of_mul_isUnit_right hunit
  obtain ⟨β, hβ⟩ := hbU.exists_left_inv
  have hv : IsUnit (res[Y, hWV] w * β) := hwU.mul (IsUnit.of_mul_eq_one _ hβ)
  obtain ⟨E', hE'⟩ := E1.exists_change hW hUm' hr' (res[Y, hWV] w * β) 0 hv
  rw [map_zero, add_zero] at hE'
  have hGreg : res[Y, hWV] g ∈ nonZeroDivisors Γ(Y, Y.basicOpen (w * b)) := by
    have := hV.isLocalization_basicOpen (w * b)
    exact IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (w * b))
      Γ(Y, Y.basicOpen (w * b)) ⟨g, hreg, rfl⟩
  have hgW : (x ≫ r).ker.ideal ⟨_, hW⟩ = Ideal.span {res[Y, hWV] g} := by
    rw [← (x ≫ r).ker.map_ideal (U := ⟨_, hW⟩) (V := ⟨V, hV⟩) hWV, hg, Ideal.map_span,
      Set.image_singleton]
    rfl
  have hgW' : (x' ≫ r').ker.ideal ⟨_, hW⟩ = Ideal.span {res[Y, hWV] g} := by
    rw [← hxx]
    exact hgW
  have hmX : r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um :=
    inf_le_inf_right Um (r.preimage_mono hWV)
  have hmX' : r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um' ≤ r' ⁻¹ᵁ V ⊓ Um' :=
    inf_le_inf_right Um' (r'.preimage_mono hWV)
  have hxE : ∀ e : (x ≫ r) ⁻¹ᵁ Y.basicOpen (w * b) ≤
      x ⁻¹ᵁ (r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um),
      x.appLE (r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um) ((x ≫ r) ⁻¹ᵁ Y.basicOpen (w * b)) e E.h =
        0 := fun e => by
    rw [hE]
    exact vanish_restrict hxUm hWV hmX D.h hx e
  have hxE1 : ∀ e : (x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b) ≤
      x' ⁻¹ᵁ (r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um'),
      x'.appLE (r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um') ((x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b)) e
        E1.h = 0 := fun e => by
    rw [hE1]
    exact vanish_restrict hxUm' hWV hmX' D'.h hx' e
  have hF0 : pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left] (res[Y, hWV] f0) * E.h =
      pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left]
        (res[Y, hWV] w * res[Y, hWV] g) := by
    rw [hE, ← map_mul (res[Y, hWV])]
    exact relation_restrict hWV hmX D.h f0 (w * g) hrel0
  have hF0' : pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left] (res[Y, hWV] f0) *
        E1.h =
      pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left]
        (res[Y, hWV] b * res[Y, hWV] g) := by
    rw [hE1, ← map_mul (res[Y, hWV])]
    exact relation_restrict hWV hmX' D'.h f0 (b * g) hc0
  have hinjE : ∀ m n : Γ(Y, Y.basicOpen (w * b)),
      pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left] m =
        pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (E.eq_zero_of_appLE_eq_zero hr _ (by rw [map_sub, h, sub_self]))
  have hinjE' : ∀ m n : Γ(Y, Y.basicOpen (w * b)),
      pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left] m =
        pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left] n → m = n := fun m n h =>
    sub_eq_zero.mp (E1.eq_zero_of_appLE_eq_zero hr' _ (by rw [map_sub, h, sub_self]))
  have hrel : ∀ f : Γ(Y, Y.basicOpen (w * b)), (p ≫ r).app _ f = 0 →
      ∃ c : Γ(Y, Y.basicOpen (w * b)),
        pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left] f * E.h =
          pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left] c ∧
        pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left] f * E'.h =
          pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left] c := by
    intro f hf
    obtain ⟨c, hc⟩ := E.exists_relation hUm hr f hf
    obtain ⟨c', hc'⟩ := E1.exists_relation hUm' hr' f (app_eq_zero_of_eq hpp hf)
    have hcg : c ∈ Ideal.span {res[Y, hWV] g} := by
      rw [← hgW, Scheme.Hom.ker_apply]
      exact E.app_relation_eq_zero_of_marking x hxUm hxE f c hc
    have hcg' : c' ∈ Ideal.span {res[Y, hWV] g} := by
      rw [← hgW', Scheme.Hom.ker_apply]
      exact E1.app_relation_eq_zero_of_marking x' hxUm' hxE1 f c' hc'
    obtain ⟨c2, rfl⟩ := Ideal.mem_span_singleton'.mp hcg
    obtain ⟨c3, rfl⟩ := Ideal.mem_span_singleton'.mp hcg'
    have k1 : res[Y, hWV] f0 * (c2 * res[Y, hWV] g) = f * (res[Y, hWV] w * res[Y, hWV] g) :=
      hinjE _ _ (by
        rw [map_mul (pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left]) (res[Y, hWV] f0),
          map_mul (pb[r, _, r ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um, inf_le_left]) f, ← hc, ← hF0]
        ring)
    have k2 : res[Y, hWV] f0 * (c3 * res[Y, hWV] g) = f * (res[Y, hWV] b * res[Y, hWV] g) :=
      hinjE' _ _ (by
        rw [map_mul (pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left])
            (res[Y, hWV] f0),
          map_mul (pb[r', _, r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', inf_le_left]) f, ← hc', ← hF0']
        ring)
    obtain ⟨m, hm⟩ : ∃ m, m = res[Y, hWV] b * c2 - res[Y, hWV] w * c3 := ⟨_, rfl⟩
    have k3 : res[Y, hWV] f0 * m * res[Y, hWV] g = 0 := by
      rw [hm]
      linear_combination (res[Y, hWV] b) * k1 - (res[Y, hWV] w) * k2
    have k4 : res[Y, hWV] f0 * m = 0 := mem_nonZeroDivisors_iff_right.mp hGreg _ k3
    have k5 : m * (res[Y, hWV] w * res[Y, hWV] g) = 0 := hinjE _ _ (by
      rw [map_mul, ← hF0, map_zero, ← mul_assoc, ← map_mul, mul_comm m, k4, map_zero,
        zero_mul])
    have k6 : m * res[Y, hWV] w = 0 :=
      mem_nonZeroDivisors_iff_right.mp hGreg _ (by rw [mul_assoc]; exact k5)
    have k7 : res[Y, hWV] b * c2 = res[Y, hWV] w * c3 :=
      sub_eq_zero.mp (hm ▸ hwU.mul_left_eq_zero.mp k6)
    refine ⟨c2 * res[Y, hWV] g, hc, ?_⟩
    rw [hE', mul_left_comm, hc', ← map_mul]
    congr 1
    linear_combination (-β * res[Y, hWV] g) * k7 + c2 * res[Y, hWV] g * hβ
  obtain ⟨e, he, hep, heh⟩ := E.exists_iso_of_same_relations E' hW hUm hUm' hr hr' hpp hrel
  have hxE' : ∀ e : (x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b) ≤
      x' ⁻¹ᵁ (r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um'),
      x'.appLE (r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um') ((x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b)) e
        E'.h = 0 := fun e => by
    change pb[x', r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um', (x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b), e]
      E'.h = 0
    rw [hE', map_mul]
    change _ * x'.appLE (r' ⁻¹ᵁ Y.basicOpen (w * b) ⊓ Um')
      ((x' ≫ r') ⁻¹ᵁ Y.basicOpen (w * b)) e E1.h = 0
    rw [hxE1 e, mul_zero]
  exact ⟨_, hWV, hW, hyW, e, he, hep,
    E.marking_comp_iso_eq E' hW hUm' hr' e he heh x x' hxx hxUm hxUm' hxE hxE'⟩

end PoleData

end HodgeAtoms
