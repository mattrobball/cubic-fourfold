module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_eq_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package
import StacksFrontier.AlgebraicGeometry.OpensCoverHom
import StacksFrontier.AlgebraicGeometry.Properties.NoetherianClosedPoints

/-!
# Uniqueness of a realization of a subdivision

Let `U ⊆ W` be a nonsingular toroidal embedding of a complex variety (the regularity of the
boundary complex is the hypothesis `hK` below), and `f₁ : W₁ ⟶ W`, `f₂ : W₂ ⟶ W` proper
birational morphisms over `𝐒` realizing subdivisions `Δ₁` and `Δ₂` of `K(W, U)` (in the sense of
`RealizesSubdivision`). When every fan of `Δ₁` is a subdivision of the fan of `Δ₂`, there is a
unique morphism `g : W₁ ⟶ W₂` with `f₂ ≫ g = f₁`, and `g` is proper, birational and toroidal
(in the sense of `IsToroidalMorphism` for the marked opens `f₁⁻¹(U)` and `f₂⁻¹(U)`); when
`Δ₁ = Δ₂`, `g` is an isomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- If `Δ₁` refines `Δ₂` cell by cell, the morphism realizing `Δ₁` factors uniquely through the
morphism realizing `Δ₂`, by a proper birational toroidal morphism over `𝐒`; when `Δ₁ = Δ₂` the
factorization is an isomorphism. Here `W`, `W₁`, `W₂` are varieties over `𝐒` (integral separated
schemes of finite type over `ℂ`), `U ⊆ W` is a nonsingular toroidal embedding, and `hK` is the
regularity of its boundary cone complex. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique"]
theorem realizationUnique
    {W W₁ W₂ : Over 𝐒}
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [AlgebraicGeometry.IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [AlgebraicGeometry.IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ₁ Δ₂ : (ConeComplex.mk _ hK).Subdivision)
    (f₁ : W₁ ⟶ W) (f₂ : W₂ ⟶ W)
    (hf₁ : RealizesSubdivision W W₁ U hK Δ₁ f₁)
    (hf₂ : RealizesSubdivision W W₂ U hK Δ₂ f₂)
    (href : ∀ c, (Δ₁.fan c).IsSubdivision (Δ₂.fan c)) :
    ∃! g : W₁ ⟶ W₂, g ≫ f₂ = f₁ ∧
      HodgeAtoms.IsToroidalMorphism (f₁.left ⁻¹ᵁ U) (f₂.left ⁻¹ᵁ U) g ∧
      (Δ₁ = Δ₂ → IsIso g) := by
  haveI : IsLocallyNoetherian W.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian W.hom
  -- Density of the pulled-back open, and its form on open subschemes.
  have hdens₁ : Dense ((f₁.left ⁻¹ᵁ U : W₁.left.Opens) : Set W₁.left) :=
    realizationUnique_dense_preimage U hK Δ₁ f₁ hf₁
  have hdens₂ : Dense ((f₂.left ⁻¹ᵁ U : W₂.left.Opens) : Set W₂.left) :=
    realizationUnique_dense_preimage U hK Δ₂ f₂ hf₂
  have hdense_open : ∀ {X : Scheme} (s : Set X), Dense s → ∀ V : X.Opens,
      Dense (Subtype.val ⁻¹' s : Set V.toScheme) := by
    intro X s hs V
    rw [dense_iff_inter_open] at hs ⊢
    intro t ht htne
    obtain ⟨t', ht'open, ht'⟩ := isOpen_induced_iff.mp ht
    obtain ⟨x, hx⟩ := htne
    have hne : (t' ∩ (V : Set X)).Nonempty := by
      refine ⟨x.val, ?_, x.property⟩
      have hx' : x ∈ Subtype.val ⁻¹' t' := ht' ▸ hx
      exact hx'
    obtain ⟨y, hy⟩ := hs (t' ∩ (V : Set X)) (ht'open.inter V.isOpen) hne
    exact ⟨⟨y, hy.1.2⟩, by rw [← ht']; exact ⟨hy.1.1, hy.2⟩⟩
  have hdenseZ : ∀ {W' : Over 𝐒} [AlgebraicGeometry.IsIntegral W'.left] [IsSeparated W'.hom]
      [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom] (φ : W' ⟶ W),
      Dense ((φ.left ⁻¹ᵁ U : W'.left.Opens) : Set W'.left) →
      ∀ (V : W'.left.Opens) (aZ : Over.mk (V.ι ≫ W'.hom) ⟶ W),
      aZ.left = V.ι ≫ φ.left →
      Dense ((aZ.left ⁻¹ᵁ U : (Over.mk (V.ι ≫ W'.hom)).left.Opens) :
        Set (Over.mk (V.ι ≫ W'.hom)).left) := by
    intro W' _ _ _ _ φ hφ V aZ haZ
    have hset : ((aZ.left ⁻¹ᵁ U : (Over.mk (V.ι ≫ W'.hom)).left.Opens) : Set (Over.mk (V.ι ≫ W'.hom)).left) =
        Subtype.val ⁻¹' ((φ.left ⁻¹ᵁ U : W'.left.Opens) : Set W'.left) := by
      ext x
      rw [haZ]
      exact Iff.rfl
    rw [hset]
    exact hdense_open _ hφ V
  -- Local factorizations at closed points of W, in cells of the boundary complex.
  have hpack : ∀ a : {pc : W.left × (toroidalBoundaryComplex W.left (U : Set W.left)).Cell //
        IsClosed ({pc.1} : Set W.left) ∧ pc.1 ∈ toroidalBoundaryComplex.carrier pc.2},
      ∃ (V : W.left.Opens) (gV : (f₁.left ⁻¹ᵁ V).toScheme ⟶ (f₂.left ⁻¹ᵁ V).toScheme),
        a.1.1 ∈ V ∧ gV ≫ (f₂.left ∣_ V) = (f₁.left ∣_ V) ∧ (Δ₁ = Δ₂ → IsIso gV) := by
    intro a
    obtain ⟨V, hV, gV, h1, h2, -⟩ := realizationUnique_localPackage U hK Δ₁ Δ₂ f₁ f₂ hf₁ hf₂ href
      a.1.1 a.2.1 a.1.2 a.2.2
    exact ⟨V, gV, hV, h1, h2⟩
  choose V gV hV hgVeq hgViso using hpack
  -- The chart neighbourhoods cover W, pulled back to any source over W.
  have hcover_gen : ∀ {W' : Over 𝐒} [AlgebraicGeometry.IsIntegral W'.left] [IsSeparated W'.hom]
      [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom] (φ : W' ⟶ W) (x : W'.left),
      ∃ a, x ∈ (φ.left ⁻¹ᵁ V a) := by
    intro W' _ _ _ _ φ x
    obtain ⟨p, hpclosed, hspec⟩ :=
      Stacks.AlgebraicGeometry.exists_specializes_closedPoint W.left (φ.left.base x)
    obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier p
    refine ⟨⟨(p, c), ⟨hpclosed, hc⟩⟩, ?_⟩
    by_contra hxnot
    have hxnot' : φ.left.base x ∉ (V ⟨(p, c), ⟨hpclosed, hc⟩⟩ : Set W.left) := hxnot
    have hsub : closure {φ.left.base x} ⊆ (V ⟨(p, c), ⟨hpclosed, hc⟩⟩ : Set W.left)ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hxnot') (V _).isOpen.isClosed_compl
    exact hsub (specializes_iff_mem_closure.mp hspec) (hV _)
  have hcover₁ : ∀ x : W₁.left, ∃ a, x ∈ (f₁.left ⁻¹ᵁ V a) := hcover_gen f₁
  have hcover₂ : ∀ x : W₂.left, ∃ a, x ∈ (f₂.left ⁻¹ᵁ V a) := hcover_gen f₂
  -- Compatibility of the local factorizations on overlaps, by uniqueness.
  have hcompat : ∀ a b,
      W₁.left.homOfLE (inf_le_left : (f₁.left ⁻¹ᵁ V a) ⊓ (f₁.left ⁻¹ᵁ V b) ≤
          f₁.left ⁻¹ᵁ V a) ≫ (gV a ≫ (f₂.left ⁻¹ᵁ V a).ι) =
        W₁.left.homOfLE inf_le_right ≫ (gV b ≫ (f₂.left ⁻¹ᵁ V b).ι) := by
    intro a b
    have key : ∀ (c : {pc : W.left × (toroidalBoundaryComplex W.left (U : Set W.left)).Cell //
          IsClosed ({pc.1} : Set W.left) ∧ pc.1 ∈ toroidalBoundaryComplex.carrier pc.2})
        (d : {pc : W.left × (toroidalBoundaryComplex W.left (U : Set W.left)).Cell //
          IsClosed ({pc.1} : Set W.left) ∧ pc.1 ∈ toroidalBoundaryComplex.carrier pc.2})
        (hle : (f₁.left ⁻¹ᵁ V c) ⊓ (f₁.left ⁻¹ᵁ V d) ≤ f₁.left ⁻¹ᵁ V c),
        (W₁.left.homOfLE hle ≫ (gV c ≫ (f₂.left ⁻¹ᵁ V c).ι)) ≫ f₂.left =
          ((f₁.left ⁻¹ᵁ V c) ⊓ (f₁.left ⁻¹ᵁ V d)).ι ≫ f₁.left := by
      intro c d hle
      simp only [Category.assoc, ← morphismRestrict_ι]
      rw [← Category.assoc (gV c) (f₂.left ∣_ V c) (V c).ι, hgVeq c, morphismRestrict_ι,
        ← Category.assoc (W₁.left.homOfLE hle) ((f₁.left ⁻¹ᵁ V c).ι) f₁.left,
        Scheme.homOfLE_ι]
    haveI : AlgebraicGeometry.IsReduced (Over.mk (((f₁.left ⁻¹ᵁ V a) ⊓ (f₁.left ⁻¹ᵁ V b)).ι ≫ W₁.hom)).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (((f₁.left ⁻¹ᵁ V a) ⊓ (f₁.left ⁻¹ᵁ V b)).toScheme))
    have hEq := realizationUnique_eq_of_comp U hK Δ₂ f₂ hf₂
      (Over.homMk (((f₁.left ⁻¹ᵁ V a) ⊓ (f₁.left ⁻¹ᵁ V b)).ι ≫ f₁.left)
        (by rw [Category.assoc, f₁.w]; rfl))
      (hdenseZ f₁ hdens₁ _ _ rfl)
      (Over.homMk (W₁.left.homOfLE inf_le_left ≫ (gV a ≫ (f₂.left ⁻¹ᵁ V a).ι))
        (by simpa only [Over.mk_hom, Category.assoc, ← f₂.w, f₁.w] using
          congrArg (· ≫ W.hom) (key a b inf_le_left)))
      (Over.homMk (W₁.left.homOfLE inf_le_right ≫ (gV b ≫ (f₂.left ⁻¹ᵁ V b).ι))
        (by rw [Category.assoc (W₁.left.homOfLE inf_le_right) (gV b ≫ (f₂.left ⁻¹ᵁ V b).ι) W₂.hom,
              ← f₂.w, Category.assoc (gV b) ((f₂.left ⁻¹ᵁ V b).ι) (f₂.left ≫ W.hom),
              ← Category.assoc ((f₂.left ⁻¹ᵁ V b).ι) f₂.left W.hom, ← morphismRestrict_ι,
              ← Category.assoc (gV b) ((f₂.left ∣_ V b) ≫ (V b).ι) W.hom,
              ← Category.assoc (gV b) (f₂.left ∣_ V b) (V b).ι, hgVeq b,
              ← Category.assoc (W₁.left.homOfLE inf_le_right) ((f₁.left ∣_ V b) ≫ (V b).ι) W.hom,
              morphismRestrict_ι,
              ← Category.assoc (W₁.left.homOfLE inf_le_right) ((f₁.left ⁻¹ᵁ V b).ι) f₁.left,
              Scheme.homOfLE_ι,
              Category.assoc ((f₁.left ⁻¹ᵁ V a ⊓ f₁.left ⁻¹ᵁ V b).ι) f₁.left W.hom, f₁.w]; rfl))
      (Over.OverMorphism.ext (by
        simp only [Over.comp_left]
        exact key a b inf_le_left))
      (Over.OverMorphism.ext (by
        show (W₁.left.homOfLE inf_le_right ≫ (gV b ≫ (f₂.left ⁻¹ᵁ V b).ι)) ≫ f₂.left =
          ((f₁.left ⁻¹ᵁ V a) ⊓ (f₁.left ⁻¹ᵁ V b)).ι ≫ f₁.left
        simp only [Category.assoc, ← morphismRestrict_ι]
        rw [← Category.assoc (gV b) (f₂.left ∣_ V b) (V b).ι, hgVeq b, morphismRestrict_ι,
          ← Category.assoc (W₁.left.homOfLE inf_le_right) ((f₁.left ⁻¹ᵁ V b).ι) f₁.left,
          Scheme.homOfLE_ι]))
    exact congrArg Over.Hom.left hEq
  -- Glue the local factorizations to a global morphism f0.
  obtain ⟨f0, hf0, -⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover (fun a => f₁.left ⁻¹ᵁ V a)
    hcover₁ (fun a => gV a ≫ (f₂.left ⁻¹ᵁ V a).ι) hcompat
  have hcov₁ : TopologicalSpace.IsOpenCover (fun a => f₁.left ⁻¹ᵁ V a) :=
    top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hcover₁ x)
  have hcov₂ : TopologicalSpace.IsOpenCover (fun a => f₂.left ⁻¹ᵁ V a) :=
    top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hcover₂ x)
  have hhom_ext₁ : ∀ {Y : Scheme} {u v : W₁.left ⟶ Y},
      (∀ a, (f₁.left ⁻¹ᵁ V a).ι ≫ u = (f₁.left ⁻¹ᵁ V a).ι ≫ v) → u = v := by
    intro Y u v huv
    exact (W₁.left.openCoverOfIsOpenCover _ hcov₁).hom_ext u v fun a => huv a
  have hhom_ext₂ : ∀ {Y : Scheme} {u v : W₂.left ⟶ Y},
      (∀ a, (f₂.left ⁻¹ᵁ V a).ι ≫ u = (f₂.left ⁻¹ᵁ V a).ι ≫ v) → u = v := by
    intro Y u v huv
    exact (W₂.left.openCoverOfIsOpenCover _ hcov₂).hom_ext u v fun a => huv a
  have hover : f0 ≫ W₂.hom = W₁.hom := by
    apply hhom_ext₁
    intro a
    rw [← Category.assoc ((f₁.left ⁻¹ᵁ V a).ι) f0 W₂.hom, hf0 a,
      Category.assoc (gV a) ((f₂.left ⁻¹ᵁ V a).ι) W₂.hom, ← f₂.w,
      ← Category.assoc ((f₂.left ⁻¹ᵁ V a).ι) f₂.left W.hom, ← morphismRestrict_ι,
      ← Category.assoc (gV a) ((f₂.left ∣_ V a) ≫ (V a).ι) W.hom,
      ← Category.assoc (gV a) (f₂.left ∣_ V a) (V a).ι, hgVeq a, morphismRestrict_ι,
      Category.assoc ((f₁.left ⁻¹ᵁ V a).ι) f₁.left W.hom, f₁.w]
  have hg_left : f0 ≫ f₂.left = f₁.left := by
    apply hhom_ext₁
    intro a
    rw [← Category.assoc ((f₁.left ⁻¹ᵁ V a).ι) f0 f₂.left, hf0 a]
    simp only [Category.assoc, ← morphismRestrict_ι]
    rw [← Category.assoc (gV a) (f₂.left ∣_ V a) (V a).ι, hgVeq a, morphismRestrict_ι]
  set g : W₁ ⟶ W₂ := Over.homMk f0 hover with hgdef
  have hg_left_g : g.left ≫ f₂.left = f₁.left := hg_left
  have hg : g ≫ f₂ = f₁ := Over.OverMorphism.ext hg_left_g
  -- The glued morphism is toroidal.
  have htor : HodgeAtoms.IsToroidalMorphism (f₁.left ⁻¹ᵁ U) (f₂.left ⁻¹ᵁ U) g := by
    have hproper : IsProper g.left := by
      haveI := hf₂.isProper
      haveI : IsProper (g.left ≫ f₂.left) := hg_left_g.symm ▸ hf₁.isProper
      exact IsProper.of_comp g.left f₂.left
    obtain ⟨i, hi_isOver, hi_rat⟩ :=
      realizationUnique_birational U hK Δ₁ Δ₂ f₁ f₂ hf₁ hf₂ g hg
    refine ⟨fun x hx => realizationUnique_sourceChart hf₁ x hx,
      fun y hy => realizationUnique_sourceChart hf₂ y hy, hproper, i, hi_isOver, hi_rat, ?_⟩
    intro q hq p hp hgp
    have hb : f₂.left.base (g.left.base p) = f₁.left.base p := by
      have hc := congrFun (congrArg (fun φ => φ.base) hg_left_g) p
      simpa using hc
    obtain ⟨p', hp'closed, hspec⟩ :=
      Stacks.AlgebraicGeometry.exists_specializes_closedPoint W.left (f₁.left.base p)
    obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier p'
    obtain ⟨V₀, hp'V, gV₀, hfact₀, hiso₀, hforall⟩ :=
      realizationUnique_localPackage U hK Δ₁ Δ₂ f₁ f₂ hf₁ hf₂ href
        p' hp'closed c hc
    clear hfact₀ hiso₀
    have hxV : f₁.left.base p ∈ V₀ := by
      by_contra hxnot
      have hsub : closure {f₁.left.base p} ⊆ (V₀ : Set W.left)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hxnot) V₀.isOpen.isClosed_compl
      exact hsub (specializes_iff_mem_closure.mp hspec) hp'V
    have hyV : f₂.left.base q ∈ V₀ := by
      have hqq : f₂.left.base q = f₁.left.base p := by rw [← hgp]; exact hb
      rw [hqq]; exact hxV
    have hxy : f₁.left.base p = f₂.left.base q := by rw [← hgp]; exact hb.symm
    obtain ⟨ξ₁, ξ₂, τ, hξ₁, hξ₂, hE1, hE2, htoric, hpull⟩ :=
      hforall p hp hxV q hq hyV hxy
    let gV' : ξ₁.chart.V.toScheme ⟶ ξ₂.chart.V.toScheme :=
      eqToHom (congrArg (fun O : W₁.left.Opens => O.toScheme) hξ₁) ≫ gV₀ ≫
        eqToHom (congrArg (fun O : W₂.left.Opens => O.toScheme) hξ₂).symm
    refine ⟨ξ₂, ξ₁, τ, gV', ?_, ?_, htoric, hE2, hpull⟩
    · ext x
      have hbx : f₂.left.base (g.left.base x) = f₁.left.base x := by
        have hc := congrFun (congrArg (fun φ => φ.base) hg_left_g) x
        simpa using hc
      rw [hξ₁, hξ₂]
      show f₁.left.base x ∈ (V₀ : Set W.left) ↔
        f₂.left.base (g.left.base x) ∈ (V₀ : Set W.left)
      rw [hbx]
    · haveI : AlgebraicGeometry.IsReduced (Over.mk (ξ₁.chart.V.ι ≫ W₁.hom)).left :=
        inferInstanceAs (AlgebraicGeometry.IsReduced ξ₁.chart.V.toScheme)
      have hEq := realizationUnique_eq_of_comp U hK Δ₂ f₂ hf₂
        (Over.homMk (ξ₁.chart.V.ι ≫ f₁.left) (by rw [Category.assoc, f₁.w]; rfl))
        (hdenseZ f₁ hdens₁ ξ₁.chart.V _ rfl)
        (Over.homMk (ξ₁.chart.V.ι ≫ g.left) (by rw [Category.assoc, g.w]; rfl))
        (Over.homMk (gV' ≫ ξ₂.chart.V.ι) (by
          calc (gV' ≫ ξ₂.chart.V.ι) ≫ W₂.hom
              = gV' ≫ (ξ₂.chart.eta ≫ ξ₂.chart.X.X.hom) := by
                rw [Category.assoc, ← ξ₂.chart.eta_over_base]
            _ = (gV' ≫ ξ₂.chart.eta) ≫ ξ₂.chart.X.X.hom := by
                simp only [gV', Category.assoc]
            _ = (ξ₁.chart.eta ≫ τ.left) ≫ ξ₂.chart.X.X.hom := by rw [hE2]
            _ = ξ₁.chart.eta ≫ ξ₁.chart.X.X.hom := by rw [Category.assoc, τ.w]
            _ = ξ₁.chart.V.ι ≫ W₁.hom := ξ₁.chart.eta_over_base))
        (Over.OverMorphism.ext (by
          show (ξ₁.chart.V.ι ≫ g.left) ≫ f₂.left = ξ₁.chart.V.ι ≫ f₁.left
          rw [Category.assoc, hg_left_g]))
        (Over.OverMorphism.ext (by
          show (gV' ≫ ξ₂.chart.V.ι) ≫ f₂.left = ξ₁.chart.V.ι ≫ f₁.left
          rw [Category.assoc]; exact hE1.symm))
      exact congrArg Over.Hom.left hEq
  -- When Δ₁ = Δ₂, glue the inverse local factorizations.
  have hiso : Δ₁ = Δ₂ → IsIso g := by
    intro hΔ
    haveI : ∀ a, IsIso (gV a) := fun a => hgViso a hΔ
    have hcompat_inv : ∀ a b,
        W₂.left.homOfLE (inf_le_left : (f₂.left ⁻¹ᵁ V a) ⊓ (f₂.left ⁻¹ᵁ V b) ≤
            f₂.left ⁻¹ᵁ V a) ≫ (inv (gV a) ≫ (f₁.left ⁻¹ᵁ V a).ι) =
          W₂.left.homOfLE inf_le_right ≫ (inv (gV b) ≫ (f₁.left ⁻¹ᵁ V b).ι) := by
      intro a b
      have keyinv : ∀ (c d : {pc : W.left × (toroidalBoundaryComplex W.left (U : Set W.left)).Cell //
            IsClosed ({pc.1} : Set W.left) ∧ pc.1 ∈ toroidalBoundaryComplex.carrier pc.2})
          (hle : (f₂.left ⁻¹ᵁ V c) ⊓ (f₂.left ⁻¹ᵁ V d) ≤ f₂.left ⁻¹ᵁ V c),
          (W₂.left.homOfLE hle ≫ (inv (gV c) ≫ (f₁.left ⁻¹ᵁ V c).ι)) ≫ f₁.left =
            ((f₂.left ⁻¹ᵁ V c) ⊓ (f₂.left ⁻¹ᵁ V d)).ι ≫ f₂.left := by
        intro c d hle
        simp only [Category.assoc, ← morphismRestrict_ι]
        rw [← Category.assoc (inv (gV c)) (f₁.left ∣_ V c) (V c).ι, ← hgVeq c,
          ← Category.assoc (inv (gV c)) (gV c) (f₂.left ∣_ V c), IsIso.inv_hom_id,
          Category.id_comp, morphismRestrict_ι,
          ← Category.assoc (W₂.left.homOfLE hle) ((f₂.left ⁻¹ᵁ V c).ι) f₂.left,
          Scheme.homOfLE_ι]
      haveI : AlgebraicGeometry.IsReduced (Over.mk (((f₂.left ⁻¹ᵁ V a) ⊓ (f₂.left ⁻¹ᵁ V b)).ι ≫ W₂.hom)).left :=
        inferInstanceAs (AlgebraicGeometry.IsReduced (((f₂.left ⁻¹ᵁ V a) ⊓ (f₂.left ⁻¹ᵁ V b)).toScheme))
      have hEq := realizationUnique_eq_of_comp U hK Δ₁ f₁ hf₁
        (Over.homMk (((f₂.left ⁻¹ᵁ V a) ⊓ (f₂.left ⁻¹ᵁ V b)).ι ≫ f₂.left)
          (by rw [Category.assoc, f₂.w]; rfl))
        (hdenseZ f₂ hdens₂ _ _ rfl)
        (Over.homMk (W₂.left.homOfLE inf_le_left ≫ (inv (gV a) ≫ (f₁.left ⁻¹ᵁ V a).ι))
          (by simpa only [Over.mk_hom, Category.assoc, ← f₁.w, f₂.w] using
            congrArg (· ≫ W.hom) (keyinv a b inf_le_left)))
        (Over.homMk (W₂.left.homOfLE inf_le_right ≫ (inv (gV b) ≫ (f₁.left ⁻¹ᵁ V b).ι))
          (by rw [Category.assoc (W₂.left.homOfLE inf_le_right) (inv (gV b) ≫ (f₁.left ⁻¹ᵁ V b).ι) W₁.hom,
                ← f₁.w, Category.assoc (inv (gV b)) ((f₁.left ⁻¹ᵁ V b).ι) (f₁.left ≫ W.hom),
                ← Category.assoc ((f₁.left ⁻¹ᵁ V b).ι) f₁.left W.hom, ← morphismRestrict_ι,
                ← Category.assoc (inv (gV b)) ((f₁.left ∣_ V b) ≫ (V b).ι) W.hom,
                ← Category.assoc (inv (gV b)) (f₁.left ∣_ V b) (V b).ι, ← hgVeq b,
                ← Category.assoc (inv (gV b)) (gV b) (f₂.left ∣_ V b), IsIso.inv_hom_id,
                Category.id_comp,
                ← Category.assoc (W₂.left.homOfLE inf_le_right) ((f₂.left ∣_ V b) ≫ (V b).ι) W.hom,
                morphismRestrict_ι,
                ← Category.assoc (W₂.left.homOfLE inf_le_right) ((f₂.left ⁻¹ᵁ V b).ι) f₂.left,
                Scheme.homOfLE_ι,
                Category.assoc ((f₂.left ⁻¹ᵁ V a ⊓ f₂.left ⁻¹ᵁ V b).ι) f₂.left W.hom, f₂.w]; rfl))
        (Over.OverMorphism.ext (by
          simp only [Over.comp_left]
          exact keyinv a b inf_le_left))
        (Over.OverMorphism.ext (by
          show (W₂.left.homOfLE inf_le_right ≫ (inv (gV b) ≫ (f₁.left ⁻¹ᵁ V b).ι)) ≫ f₁.left =
            ((f₂.left ⁻¹ᵁ V a) ⊓ (f₂.left ⁻¹ᵁ V b)).ι ≫ f₂.left
          simp only [Category.assoc, ← morphismRestrict_ι]
          rw [← Category.assoc (inv (gV b)) (f₁.left ∣_ V b) (V b).ι, ← hgVeq b,
            ← Category.assoc (inv (gV b)) (gV b) (f₂.left ∣_ V b), IsIso.inv_hom_id,
            Category.id_comp, morphismRestrict_ι,
            ← Category.assoc (W₂.left.homOfLE inf_le_right) ((f₂.left ⁻¹ᵁ V b).ι) f₂.left,
            Scheme.homOfLE_ι]))
      exact congrArg Over.Hom.left hEq
    obtain ⟨f0', hf0', -⟩ := Stacks.AlgebraicGeometry.Scheme.existsUnique_hom_of_opens_cover (fun a => f₂.left ⁻¹ᵁ V a)
      hcover₂ (fun a => inv (gV a) ≫ (f₁.left ⁻¹ᵁ V a).ι) hcompat_inv
    have hover' : f0' ≫ W₁.hom = W₂.hom := by
      apply hhom_ext₂
      intro a
      rw [← Category.assoc ((f₂.left ⁻¹ᵁ V a).ι) f0' W₁.hom, hf0' a,
        Category.assoc (inv (gV a)) ((f₁.left ⁻¹ᵁ V a).ι) W₁.hom, ← f₁.w,
        ← Category.assoc ((f₁.left ⁻¹ᵁ V a).ι) f₁.left W.hom, ← morphismRestrict_ι,
        ← Category.assoc (inv (gV a)) ((f₁.left ∣_ V a) ≫ (V a).ι) W.hom,
        ← Category.assoc (inv (gV a)) (f₁.left ∣_ V a) (V a).ι, ← hgVeq a,
        ← Category.assoc (inv (gV a)) (gV a) (f₂.left ∣_ V a), IsIso.inv_hom_id,
        Category.id_comp, morphismRestrict_ι,
        Category.assoc ((f₂.left ⁻¹ᵁ V a).ι) f₂.left W.hom, f₂.w]
    set g' : W₂ ⟶ W₁ := Over.homMk f0' hover' with hg'def
    refine ⟨⟨g', ?_, ?_⟩⟩
    · apply Over.OverMorphism.ext
      show f0 ≫ f0' = 𝟙 W₁.left
      apply hhom_ext₁
      intro a
      rw [← Category.assoc ((f₁.left ⁻¹ᵁ V a).ι) f0 f0', hf0 a,
        Category.assoc, hf0' a,
        ← Category.assoc (gV a) (inv (gV a)) ((f₁.left ⁻¹ᵁ V a).ι),
        IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
    · apply Over.OverMorphism.ext
      show f0' ≫ f0 = 𝟙 W₂.left
      apply hhom_ext₂
      intro a
      rw [← Category.assoc ((f₂.left ⁻¹ᵁ V a).ι) f0' f0, hf0' a,
        Category.assoc, hf0 a,
        ← Category.assoc (inv (gV a)) (gV a) ((f₂.left ⁻¹ᵁ V a).ι),
        IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
  refine ⟨g, ⟨hg, htor, hiso⟩, ?_⟩
  intro g' hg'
  exact realizationUnique_eq_of_comp U hK Δ₂ f₂ hf₂ f₁ hdens₁ g' g hg'.1 hg

end HodgeAtoms
