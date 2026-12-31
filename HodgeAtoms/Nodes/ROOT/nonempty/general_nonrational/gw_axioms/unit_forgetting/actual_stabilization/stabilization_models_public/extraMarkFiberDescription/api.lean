module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Bicategory
open TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- Unfolding of the extra-mark fibre description into its five clauses. -/
theorem extraMarkFiberDescription_iff {n : ℕ} (hn : 1 ≤ n)
    {S : Scheme.{u}} {fY : Scheme.{u}} {sY : fY ⟶ S}
    {fY' : Scheme.{u}} {sY' : fY' ⟶ S}
    (F : PrestableMap sY' n) (G : PrestableMap sY (n - 1))
    (targetIso : fY ≅ fY')
    (r : F.curve.total ⟶ G.curve.total)
    (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total)
    (hδ : δ ≫ G.curve.toBase = 𝟙 S) :
    extraMarkFiberDescription hn F G targetIso r hbase δ hδ ↔
  targetIso.hom ≫ sY' = sY ∧
  r ≫ G.map ≫ targetIso.hom = F.map ∧
  F.curve.marking (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) ≫ r = δ ∧
  (∀ i : Fin (n - 1), F.curve.marking (Fin.cast (by omega) i.succ) ≫ r = G.curve.marking i) ∧
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      let C' := (F.pullback t).curve
      let C := (G.pullback t).curve
      let rₜ : C'.total ⟶ C.total :=
        pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hbase]) (by simp)
      let δₜ : Spec (.of K) ⟶ C.total :=
        pullback.lift (t ≫ δ) (𝟙 _)
          (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
      let k := IsLocalRing.closedPoint K
      let p := δₜ k
      ExtraMarkGeometricFiberDescription C' C rₜ δₜ
        (Fin.cast (by omega) (0 : Fin (n - 1 + 1))) (fun i => Fin.cast (by omega) i.succ)
        (fun _ {_Z} e attachments =>
          e ≫ rₜ = e ≫ C'.toBase ≫ δₜ ∧
          (p ∉ C.toBase.smoothLocus →
            ∃ (q₀ q₁ : C'.total), q₀ ≠ q₁ ∧ attachments = {q₀, q₁} ∧
              q₀ ∉ C'.toBase.smoothLocus ∧ q₁ ∉ C'.toBase.smoothLocus)) := Iff.rfl

end HodgeAtoms.Stack
