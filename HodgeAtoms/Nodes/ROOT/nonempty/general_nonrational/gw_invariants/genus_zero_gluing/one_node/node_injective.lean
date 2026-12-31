module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

public section
open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
universe u

theorem holdsViaSome_unramified_of_injective {F : SchemePresheaf.{u}} {T : Scheme.{u}}
    (q : F ⟶ yoneda.obj T) (h : HoldsViaSome @LocallyOfFiniteType q)
    (inj : ∀ {X Y : Scheme.{u}} (i : X ⟶ Y), Surjective i →
      ∀ a b : F.obj (op Y), F.map i.op a = F.map i.op b →
        q.app (op Y) a = q.app (op Y) b → a = b) :
    HoldsViaSome @Unramified q := by
  obtain ⟨π, hπ⟩ := h
  let p := yoneda.preimage (π.a ≫ q)
  have hp : yoneda.map p = π.a ≫ q := yoneda.map_preimage _
  have : LocallyOfFiniteType p := hπ
  suffices FormallyUnramified p from ⟨π, show Unramified p from ⟨⟩⟩
  apply FormallyUnramified.of_hom_ext
  intro R S φ hs hn g₁ g₂ he hg
  have hi : Surjective (Spec.map φ) := by
    constructor
    change Function.Surjective (PrimeSpectrum.comap φ.hom)
    intro x
    change x ∈ Set.range (PrimeSpectrum.comap φ.hom)
    rw [range_comap_of_surjective S φ.hom hs]
    intro a ha
    exact x.isPrime.mem_of_pow_mem (n := 2)
      (show a ^ 2 ∈ x.asIdeal from (show RingHom.ker φ.hom ^ 2 ≤ x.asIdeal by rw [hn]; exact bot_le)
        (Ideal.pow_mem_pow ha _))
  have hab : yoneda.map g₁ ≫ π.a = yoneda.map g₂ ≫ π.a := by
    apply yonedaEquiv.injective
    apply inj (Spec.map φ) hi
    · rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, he]
    · rw [← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc, Category.assoc,
        ← hp, ← yoneda.map_comp, ← yoneda.map_comp, hg]
  let a := yoneda.map g₂ ≫ π.a
  let r := π.isEtaleAtlas.relativelyRepresentable
  let c := r.isPullback' a
  have et : Etale (r.snd a) := π.isEtaleAtlas.etale_snd a
  let l := c.lift (yoneda.map g₁) (𝟙 _) (hab.trans (Category.id_comp a).symm)
  let m := c.lift (yoneda.map g₂) (𝟙 _) (Category.id_comp a).symm
  have e : yoneda.preimage l = yoneda.preimage m := by
    refine ext_of_surjective_of_formallyUnramified (r.snd a) ?_ (Spec.map φ) ?_
    · apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      simp only [l, m, IsPullback.lift_snd]
    · apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      apply c.hom_ext
      · simp only [Category.assoc, l, m, IsPullback.lift_fst, ← yoneda.map_comp, he]
      · simp only [Category.assoc, l, m, IsPullback.lift_snd]
  have eq : l = m := by simpa using congrArg yoneda.map e
  apply yoneda.map_injective
  simpa only [l, m, IsPullback.lift_fst] using congrArg (· ≫ yoneda.map (r.fst' a)) eq

end HodgeAtoms.Stack
