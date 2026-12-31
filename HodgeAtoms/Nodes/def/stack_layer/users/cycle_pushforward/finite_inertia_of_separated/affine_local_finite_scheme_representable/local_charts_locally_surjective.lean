module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.AlgebraicGeometry.Sites.Representability

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Compatible scheme representatives over the affine opens of the base give a locally
surjective family of maps to the represented presheaf. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_affine_local_finite_scheme.representable.local_charts_locally_surjective"]
theorem finite_scheme_of_affine_local_finite_scheme_representable_localChartsLocallySurjective
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (q : F ⟶ yoneda.obj E)
    (hLoc : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ U)
        (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
        iso.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc fun i : E.affineOpens =>
        (((hLoc i.1 i.2).choose_spec.choose_spec).choose).hom ≫
          pullback.fst q (yoneda.map (Scheme.Opens.ι i.1))) := by
  classical
  refine ⟨?_⟩
  intro T s
  let p := Sigma.desc fun i : E.affineOpens =>
    (((hLoc i.1 i.2).choose_spec.choose_spec).choose).hom ≫
      pullback.fst q (yoneda.map (Scheme.Opens.ι i.1))
  have hCover : Presheaf.imageSieve p s ∈ Scheme.zariskiTopology T := by
    let affineCover : E.OpenCover :=
      { I₀ := E.affineOpens
        X i := i.1.toScheme
        f i := i.1.ι
        mem₀ := by
          rw [Scheme.presieve₀_mem_precoverage_iff]
          refine ⟨fun x ↦ ?_, fun i ↦ inferInstance⟩
          obtain ⟨U, _hU, hxU, _⟩ := exists_isAffineOpen_mem_and_subset
            (show (x : E) ∈ (⊤ : E.Opens) by trivial)
          exact ⟨⟨U, _hU⟩, ⟨⟨x, hxU⟩, rfl⟩⟩ }
    let cover : T.OpenCover := affineCover.pullback₁ (q.app (Opposite.op T) s)
    have hImage (i : cover.I₀) : Presheaf.imageSieve p s (cover.f i) := by
      let j := cover.f i
      let k := affineCover.pullbackHom (q.app (Opposite.op T) s) i
      let e := ((hLoc i.1 i.2).choose_spec.choose_spec).choose
      let x := F.map j.op s
      have hpb : j ≫ q.app (Opposite.op T) s = k ≫ affineCover.f i := by
        simpa [j, k, cover] using
          (affineCover.pullbackHom_map (q.app (Opposite.op T) s) i).symm
      have hBase : yonedaEquiv.symm x ≫ q =
          yoneda.map k ≫ yoneda.map (i.1.ι) := by
        apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
        rw [NatTrans.naturality_apply]
        simpa [CategoryTheory.yoneda_map_app] using hpb
      let m : yoneda.obj (cover.X i) ⟶ pullback q (yoneda.map (i.1.ι)) :=
        pullback.lift (yonedaEquiv.symm x) (yoneda.map k) hBase
      let z := yoneda.preimage (m ≫ e.inv)
      have hz : yoneda.map z = m ≫ e.inv := by simp [z]
      let chart := e.hom ≫ pullback.fst q (yoneda.map (i.1.ι))
      have hMor : yoneda.map z ≫ chart = yonedaEquiv.symm x := by
        rw [hz]
        simp [chart, m, Category.assoc]
      have hx : chart.app (Opposite.op (cover.X i)) z = x := by
        have h := congrArg yonedaEquiv hMor
        simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          Equiv.apply_symm_apply] using h
      let incl := Sigma.ι (fun i : E.affineOpens =>
        yoneda.obj ((hLoc i.1 i.2).choose)) i
      have hDesc : incl ≫ p = chart := by
        simp [incl, p, chart, e]
      refine ⟨incl.app (Opposite.op (cover.X i)) z, ?_⟩
      calc
        p.app (Opposite.op (cover.X i)) (incl.app (Opposite.op (cover.X i)) z) =
            (incl ≫ p).app (Opposite.op (cover.X i)) z := by simp
        _ = chart.app (Opposite.op (cover.X i)) z := by rw [hDesc]
        _ = x := hx
    refine Scheme.zariskiTopology.superset_covering ?_ cover.mem_grothendieckTopology
    intro V f hf
    rcases (Sieve.mem_ofArrows_iff (Y := cover.X) (f := cover.f) f).mp hf with
      ⟨i, g, rfl⟩
    exact (Presheaf.imageSieve p s).downward_closed (hImage i) g
  exact hCover

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
