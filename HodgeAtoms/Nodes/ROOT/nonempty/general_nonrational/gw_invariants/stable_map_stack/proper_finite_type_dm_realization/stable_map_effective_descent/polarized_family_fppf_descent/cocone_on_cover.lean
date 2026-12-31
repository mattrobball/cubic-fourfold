module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.ProjIso
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.CategoryTheory.MorphismProperty.Limits
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedStackRepresentable
import StacksFrontier.AlgebraicGeometry.Quot.PolarizedStackUnconditional
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Size.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.polarized_family_fppf_descent.cocone_of_effective

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The composition law of the comparisons of invertible sheaves, read on the underlying modules,
is the composition law of morphisms of polarized families. -/
private theorem lineBundleIso_heq {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (hh : h = f ≫ g) (L : InvertibleSheaf Z) (M : InvertibleSheaf Y) (N : InvertibleSheaf X)
    (e : (InvertibleSheaf.pullback h).obj L ≅ N) (eg : (InvertibleSheaf.pullback g).obj L ≅ M)
    (ef : (InvertibleSheaf.pullback f).obj M ≅ N)
    (he : e = eqToIso (by rw [hh]) ≪≫ ((InvertibleSheaf.pullbackComp f g).app L).symm ≪≫
      (InvertibleSheaf.pullback f).mapIso eg ≪≫ ef) :
    HEq ((SheafOfModules.isInvertible X).ι.mapIso e)
      ((Scheme.Modules.pullbackComp f g).symm.app L.obj ≪≫
        (Scheme.Modules.pullback f).mapIso ((SheafOfModules.isInvertible Y).ι.mapIso eg) ≪≫
        (SheafOfModules.isInvertible X).ι.mapIso ef) := by
  subst hh
  subst he
  refine heq_of_eq (Iso.ext ?_)
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.ι_map,
    InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map, Category.assoc]
  -- the remaining transports run between definitionally equal modules
  exact (Category.id_comp _).trans (congrArg ((Scheme.Modules.pullbackComp f g).inv.app L.obj ≫ ·)
    ((Category.id_comp _).trans ((Category.id_comp _).trans
      (congrArg ((Scheme.Modules.pullback f).map eg.hom.hom ≫ ·)
        (Category.id_comp ef.hom.hom)))))

/-- The polarized families over a fppf covering sieve of a scheme `S` descend on a covering
family of the sieve: there are a scheme over `S`, an fppf covering family of arrows of the sieve,
and compatible Cartesian squares from the members of the family to that scheme. -/
@[blueprint "polarized_family_cocone_on_cover"]
theorem exists_polarized_cocone_on_fppf_cover {S : Scheme.{0}} (R : Sieve S)
    (hR : R ∈ Scheme.fppfTopology S)
    (X : R.arrows.category → Scheme.{0}) (p : ∀ i, X i ⟶ i.obj.left)
    [∀ i, IsProper (p i)] [∀ i, Flat (p i)] [∀ i, LocallyOfFinitePresentation (p i)]
    (L : ∀ i, InvertibleSheaf (X i)) [∀ i, Stacks.Ample.IsInvertibleModule (X i) (L i).obj]
    (hL : ∀ i, Stacks.RelativeAmple.IsRelativelyAmple (p i) (L i).obj)
    (c : ∀ {i j : R.arrows.category} (_ : i ⟶ j), X i ⟶ X j)
    (sq : ∀ {i j : R.arrows.category} (w : i ⟶ j), IsPullback (c w) (p i) (p j) w.hom.left)
    (c_comp : ∀ {i j k : R.arrows.category} (w : i ⟶ j) (w' : j ⟶ k),
      c (w ≫ w') = c w ≫ c w')
    (ε : ∀ {i j : R.arrows.category} (w : i ⟶ j),
      (InvertibleSheaf.pullback (c w)).obj (L j) ≅ L i)
    (ε_comp : ∀ {i j k : R.arrows.category} (w : i ⟶ j) (w' : j ⟶ k), ε (w ≫ w') =
      eqToIso (by rw [c_comp]) ≪≫
        ((InvertibleSheaf.pullbackComp (c w) (c w')).app (L k)).symm ≪≫
        (InvertibleSheaf.pullback (c w)).mapIso (ε w') ≪≫ ε w) :
    ∃ (C : Scheme.{0}) (π : C ⟶ S) (α : Type 1) (I : α → R.arrows.category)
      (a : ∀ n, X (I n) ⟶ C),
      Sieve.ofArrows (fun n => (I n).obj.left) (fun n => (I n).obj.hom) ∈ Scheme.fppfTopology S ∧
      (∀ n, IsPullback (a n) (p (I n)) π (I n).obj.hom) ∧
      ∀ ⦃k : R.arrows.category⦄ (n m : α) (u : k ⟶ I n) (v : k ⟶ I m),
        c u ≫ a n = c v ≫ a m := by
  have : MorphismProperty.IsStableUnderBaseChange
      ((@Flat : MorphismProperty Scheme.{0}) ⊓ @LocallyOfFinitePresentation) :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have : MorphismProperty.IsMultiplicative
      ((@Flat : MorphismProperty Scheme.{0}) ⊓ @LocallyOfFinitePresentation) :=
    { id_mem := fun Y => ⟨(inferInstance : Flat (𝟙 Y)),
        (inferInstance : LocallyOfFinitePresentation (𝟙 Y))⟩
      comp_mem := fun a b ha hb => by
        have : Flat a := ha.1
        have : LocallyOfFinitePresentation a := ha.2
        have : Flat b := hb.1
        have : LocallyOfFinitePresentation b := hb.2
        exact ⟨(inferInstance : Flat (a ≫ b)),
          (inferInstance : LocallyOfFinitePresentation (a ≫ b))⟩ }
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.mem_grothendieckTopology_iff
    (P := (@Flat : MorphismProperty Scheme.{0}) ⊓ @LocallyOfFinitePresentation)).1 hR
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({S} : Set Scheme.{0})
  let T : B.Schemes := ⟨S, hB S rfl⟩
  obtain ⟨V, hV, ⟨φ⟩⟩ := Stacks.AlgebraicGeometry.exists_isCovering_refining_fppfCovering B T
    𝒰.toPreZeroHypercover 𝒰.mem₀
  have hVR : ∀ n, R (B.inclusion.map (V.f n)) := by
    intro n
    have h : φ.h₀ n ≫ 𝒰.f (φ.s₀ n) = B.inclusion.map (V.f n) := φ.w₀ n
    rw [← h]
    exact R.downward_closed (h𝒰 _ _ (Presieve.ofArrows.mk _)) _
  have hmem : ∀ ⦃W : B.Schemes⦄ (f : W ⟶ T), Sieve.ofArrows V.X V.f f →
      R (B.inclusion.map f) := by
    intro W f hf
    obtain ⟨n, g, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hf
    rw [Functor.map_comp]
    exact R.downward_closed (hVR n) _
  let o : ∀ ⦃W : B.Schemes⦄ (f : W ⟶ T), Sieve.ofArrows V.X V.f f → R.arrows.category :=
    fun W f hf => ⟨Over.mk (B.inclusion.map f), hmem f hf⟩
  let homOf : ∀ ⦃W W' : B.Schemes⦄ ⦃f : W ⟶ T⦄ ⦃g : W' ⟶ T⦄ (hf : Sieve.ofArrows V.X V.f f)
      (hg : Sieve.ofArrows V.X V.f g) (w : W' ⟶ W), w ≫ f = g → (o g hg ⟶ o f hf) :=
    fun W W' f g hf hg w h => ObjectProperty.homMk (Over.homMk (B.inclusion.map w) (by
      change B.inclusion.map w ≫ B.inclusion.map f = B.inclusion.map g
      rw [← Functor.map_comp, h]))
  let fam : ∀ ⦃W : B.Schemes⦄ (f : W ⟶ T), Sieve.ofArrows V.X V.f f → PolarizedFamily B :=
    fun W f hf =>
      { base := W
        total := X (o f hf)
        toBase := p (o f hf)
        proper := (inferInstance : IsProper (p (o f hf)))
        flat := (inferInstance : Flat (p (o f hf)))
        finitePresentation :=
          ⟨(inferInstance : LocallyOfFinitePresentation (p (o f hf))),
            (inferInstance : QuasiCompact (p (o f hf))),
            (inferInstance : QuasiSeparated (p (o f hf)))⟩
        lineBundle := (L (o f hf)).obj
        invertible :=
          (inferInstance : Stacks.Ample.IsInvertibleModule (X (o f hf)) (L (o f hf)).obj)
        relativelyAmple := hL (o f hf) }
  let t : ∀ ⦃W W' : B.Schemes⦄ ⦃f : W ⟶ T⦄ ⦃g : W' ⟶ T⦄ (hf : Sieve.ofArrows V.X V.f f)
      (hg : Sieve.ofArrows V.X V.f g) (w : W' ⟶ W), w ≫ f = g → (fam g hg ⟶ fam f hf) :=
    fun W W' f g hf hg w h =>
      { baseMap := w
        totalMap := c (homOf hf hg w h)
        cartesian := sq (homOf hf hg w h)
        lineBundleIso := (SheafOfModules.isInvertible _).ι.mapIso (ε (homOf hf hg w h)) }
  have key := exists_cartesian_cocone_of_forall_isEffective (polarizedProjection B)
    (Sieve.ofArrows V.X V.f)
    (fun D => Stacks.AlgebraicGeometry.SieveDescentDatum.isEffective_polarized V hV D)
    (fun W f hf => ⟨fam f hf, rfl⟩) t
    (fun W W' f g hf hg w h => by
      have := (Stacks.AlgebraicGeometry.polarizedProjection_isFiberedInGroupoids_unconditional
        (B := B)).isStronglyCartesian (t hf hg w h)
      exact (inferInstance : (polarizedProjection B).IsCartesian
        ((polarizedProjection B).map (t hf hg w h)) (t hf hg w h)))
    (fun W W' Z f g k hf hg hk w w' w'' h h' h'' hw => by
      subst hw
      have hmul : homOf hf hk (w' ≫ w) h'' = homOf hg hk w' h' ≫ homOf hf hg w h := by
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        exact B.inclusion.map_comp w' w
      refine PolarizedFamily.Hom.ext rfl ?_ ?_
      · change c (homOf hf hk (w' ≫ w) h'') =
          c (homOf hg hk w' h') ≫ c (homOf hf hg w h)
        rw [hmul, c_comp]
      · change HEq ((SheafOfModules.isInvertible _).ι.mapIso (ε (homOf hf hk (w' ≫ w) h'')))
          ((Scheme.Modules.pullbackComp (c (homOf hg hk w' h'))
              (c (homOf hf hg w h))).symm.app (L (o f hf)).obj ≪≫
            (Scheme.Modules.pullback (c (homOf hg hk w' h'))).mapIso
              ((SheafOfModules.isInvertible _).ι.mapIso (ε (homOf hf hg w h))) ≪≫
            (SheafOfModules.isInvertible _).ι.mapIso (ε (homOf hg hk w' h')))
        rw [hmul]
        exact lineBundleIso_heq _ _ _ (c_comp _ _) _ _ _ _ _ _ (ε_comp _ _))
  obtain ⟨x, ζ, hcart, hcocone⟩ := key
  -- the base of the descended family is the chosen object for `S`
  have hsquare : ∀ (y : PolarizedFamily B) (T' : B.Schemes) (hy : y.base = T')
      ⦃W : B.Schemes⦄ (f : W ⟶ T') (z : PolarizedFamily B) (hz : z.base = W) (ψ : z ⟶ y)
      (_ : (polarizedProjection B).IsHomLift f ψ),
      IsPullback ψ.totalMap (z.toBase ≫ eqToHom (congrArg B.inclusion.obj hz))
        (y.toBase ≫ eqToHom (congrArg B.inclusion.obj hy)) (B.inclusion.map f) := by
    intro y T' hy W f z hz ψ hψ
    subst hy
    subst hz
    have hbase : ψ.baseMap = f :=
      (IsHomLift.fac' (polarizedProjection B) f ψ).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    rw [← hbase]
    simpa using ψ.cartesian
  have hsquare' : ∀ ⦃W : B.Schemes⦄ (f : W ⟶ T) (hf : Sieve.ofArrows V.X V.f f),
      IsPullback (ζ f hf).totalMap (p (o f hf))
        (x.1.toBase ≫ eqToHom (congrArg B.inclusion.obj x.2)) (B.inclusion.map f) := by
    intro W f hf
    have h := hsquare x.1 T x.2 f (fam f hf) rfl (ζ f hf) (hcart f hf).toIsHomLift
    rw [eqToHom_refl, Category.comp_id] at h
    exact h
  have hVmem : ∀ n, Sieve.ofArrows V.X V.f (V.f n) := fun n => Sieve.ofArrows_mk V.X V.f n
  refine ⟨x.1.total, x.1.toBase ≫ eqToHom (congrArg B.inclusion.obj x.2), V.I₀,
    fun n => o (V.f n) (hVmem n), fun n => (ζ (V.f n) (hVmem n)).totalMap, ?_,
    fun n => hsquare' (V.f n) (hVmem n), ?_⟩
  · have h : V.presieve₀ ∈ Scheme.fppfPrecoverage.comap B.inclusion T :=
      B.isFppfCovering_of_isCovering hV
    rw [Precoverage.mem_comap_iff, ← PreZeroHypercover.presieve₀_map] at h
    exact Precoverage.generate_mem_toGrothendieck h
  · intro k n m u v
    have hPsize : B.Contains (pullback (B.inclusion.map (V.f n)) (B.inclusion.map (V.f m))) :=
      lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_pullback_le _ _)
        (max_lt (V.X n).2 (V.X m).2)
    let P : B.Schemes := ⟨pullback (B.inclusion.map (V.f n)) (B.inclusion.map (V.f m)), hPsize⟩
    let pr₁ : P ⟶ V.X n := ObjectProperty.homMk (pullback.fst _ _)
    let pr₂ : P ⟶ V.X m := ObjectProperty.homMk (pullback.snd _ _)
    have hg : Sieve.ofArrows V.X V.f (pr₁ ≫ V.f n) := Sieve.downward_closed _ (hVmem n) pr₁
    have h₂ : pr₂ ≫ V.f m = pr₁ ≫ V.f n := by
      apply B.inclusion.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      exact pullback.condition.symm
    have e₁ : c (homOf (hVmem n) hg pr₁ rfl) ≫ (ζ (V.f n) (hVmem n)).totalMap =
        (ζ (pr₁ ≫ V.f n) hg).totalMap :=
      congrArg PolarizedFamily.Hom.totalMap (hcocone (hVmem n) hg pr₁ rfl)
    have e₂ : c (homOf (hVmem m) hg pr₂ h₂) ≫ (ζ (V.f m) (hVmem m)).totalMap =
        (ζ (pr₁ ≫ V.f n) hg).totalMap :=
      congrArg PolarizedFamily.Hom.totalMap (hcocone (hVmem m) hg pr₂ h₂)
    have huv : u.hom.left ≫ B.inclusion.map (V.f n) = v.hom.left ≫ B.inclusion.map (V.f m) :=
      (Over.w u.hom).trans (Over.w v.hom).symm
    let l₀ : k.obj.left ⟶ pullback (B.inclusion.map (V.f n)) (B.inclusion.map (V.f m)) :=
      pullback.lift u.hom.left v.hom.left huv
    let l : k ⟶ o (pr₁ ≫ V.f n) hg := ObjectProperty.homMk (Over.homMk l₀ (by
      change l₀ ≫ B.inclusion.map (pr₁ ≫ V.f n) = k.obj.hom
      rw [Functor.map_comp]
      change l₀ ≫ pullback.fst _ _ ≫ B.inclusion.map (V.f n) = k.obj.hom
      rw [pullback.lift_fst_assoc]
      exact Over.w u.hom))
    have hu : u = l ≫ homOf (hVmem n) hg pr₁ rfl := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact (pullback.lift_fst u.hom.left v.hom.left huv).symm
    have hv : v = l ≫ homOf (hVmem m) hg pr₂ h₂ := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact (pullback.lift_snd u.hom.left v.hom.left huv).symm
    calc c u ≫ (ζ (V.f n) (hVmem n)).totalMap
        = c l ≫ c (homOf (hVmem n) hg pr₁ rfl) ≫ (ζ (V.f n) (hVmem n)).totalMap := by
          rw [← Category.assoc, ← c_comp, ← hu]
      _ = c l ≫ c (homOf (hVmem m) hg pr₂ h₂) ≫ (ζ (V.f m) (hVmem m)).totalMap := by
          rw [e₁, e₂]
      _ = c v ≫ (ζ (V.f m) (hVmem m)).totalMap := by
          rw [← Category.assoc, ← c_comp, ← hv]

end HodgeAtoms.HilbertGraph
