module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Polarization data for genus-zero stable maps

For a scheme `Y` over a base scheme `B` with an invertible sheaf `H` that is very ample on every
geometric fibre of `Y ⟶ B`, a polarization system for `n`-marked degree-`d` genus-zero stable maps
to `Y`: the log relative dualizing sheaf `ω_{C/S}(x_1 + ⋯ + x_n)` and the polarization
`A_ξ ≅ ω_{C/S}(x_1 + ⋯ + x_n) ⊗ f^* (H^{⊗ 3})` of every marked map `ξ` over every `B`-scheme `S`,
functorial under Cartesian pullbacks, with very ample fibres of degree `3 * d + n - 2` and locally
free pushforward of rank `3 * d + n - 1` on stable maps of fibrewise `H`-degree `d`. Any base
scheme, any universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

namespace Stack

universe u

noncomputable section

/-- A genus-zero stable-map polarization system for `n`-marked degree-`d` stable maps into a
scheme `Y` over a base scheme `B`, equipped with an invertible sheaf `H` that is very ample on
every geometric fibre `Y_s` of `Y ⟶ B`, and `3 ≤ 3 * d + n`: for each `B`-scheme `S` and
genus-zero marked map `ξ` over `S` to `Y`, it specifies the log relative dualizing invertible sheaf
`ω_{C/S}(x_1 + ⋯ + x_n)` and the polarization invertible sheaf
`A_ξ ≅ ω_{C/S}(x_1 + ⋯ + x_n) ⊗ f^* (H^{⊗ 3})`, functorial under Cartesian pullbacks of marked
families along morphisms of `B`-schemes, such that on every stable map `ξ` of fibrewise `H`-degree
`d` the fibre polarizations are very ample of Euler degree `e = 3 * d + n - 2` (and the twisted
dualizing sheaf has fibre degree `n - 2`) and the pushforward `π_* A_ξ` is locally free of rank
`e + 1 = 3 * d + n - 1`. -/
@[blueprint "def.stack_layer.users.concepts.stable_map_polarization_data"]
structure StableMapPolarizationData
    {B : Scheme.{u}} (Y : Over B)
    (H : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H))
    (n d : ℕ) (hd : 3 ≤ 3 * d + n) where
  logDualizing (S : Over B)
      (ξ : MarkedMapObject Y.hom S.hom n) :
      TauCeti.AlgebraicGeometry.InvertibleSheaf ξ.of.obj.curve.total
  sheaf (S : Over B)
      (ξ : MarkedMapObject Y.hom S.hom n) :
      TauCeti.AlgebraicGeometry.InvertibleSheaf ξ.of.obj.curve.total
  sheafIso (S : Over B)
      (ξ : MarkedMapObject Y.hom S.hom n) :
      sheaf S ξ ≅
        TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          (logDualizing S ξ)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (ξ.of.obj.map ≫ Limits.pullback.fst _ _)).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct H H) H))
  fiber_veryAmple_and_degree (S : Over B)
      (ξ : MarkedMapObject Y.hom S.hom n)
      (h_stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj)
      (h_deg :
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (s : Spec (.of K) ⟶ S.left),
          let C_s := Limits.pullback ξ.of.obj.curve.toBase s
          let p_C : C_s ⟶ ξ.of.obj.curve.total := Limits.pullback.fst ξ.of.obj.curve.toBase s
          letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ))
      (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left) :
      let C_s := Limits.pullback ξ.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.of.obj.curve.total := Limits.pullback.fst ξ.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj (logDualizing S ξ)) =
          (n : ℤ) - 2 ∧
      HodgeAtoms.IsVeryAmple K C_s
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj (sheaf S ξ)) ∧
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj (sheaf S ξ)) =
          ((3 * d + n - 2 : ℕ) : ℤ)
  pullbackIso {S T : Over B} (a : S ⟶ T)
      (y : MarkedMapObject Y.hom S.hom n)
      (x : MarkedMapObject Y.hom T.hom n)
      (u : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
      (h_pb : CategoryTheory.IsPullback u y.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
      (h_mark : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u = a.left ≫ x.of.obj.curve.marking i)
      (h_f : u ≫ (x.of.obj.map ≫ Limits.pullback.fst _ _) = (y.of.obj.map ≫ Limits.pullback.fst _ _)) :
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback u).obj (sheaf T x) ≅ sheaf S y
  pullbackIso_id (S : Over B)
      (y : MarkedMapObject Y.hom S.hom n)
      (h_pb : CategoryTheory.IsPullback (𝟙 y.of.obj.curve.total) y.of.obj.curve.toBase y.of.obj.curve.toBase (CommaMorphism.left (𝟙 S)))
      (h_mark : ∀ i : Fin n, y.of.obj.curve.marking i ≫ 𝟙 y.of.obj.curve.total = CommaMorphism.left (𝟙 S) ≫ y.of.obj.curve.marking i)
      (h_f : 𝟙 y.of.obj.curve.total ≫ (y.of.obj.map ≫ Limits.pullback.fst _ _) = (y.of.obj.map ≫ Limits.pullback.fst _ _)) :
      pullbackIso (𝟙 S) y y (𝟙 y.of.obj.curve.total) h_pb h_mark h_f =
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackId y.of.obj.curve.total).app (sheaf S y)
  pullbackIso_comp {R S T : Over B} (a₁ : R ⟶ S) (a₂ : S ⟶ T)
      (z : MarkedMapObject Y.hom R.hom n)
      (y : MarkedMapObject Y.hom S.hom n)
      (x : MarkedMapObject Y.hom T.hom n)
      (u₁ : z.of.obj.curve.total ⟶ y.of.obj.curve.total)
      (u₂ : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
      (h_pb1 : CategoryTheory.IsPullback u₁ z.of.obj.curve.toBase y.of.obj.curve.toBase a₁.left)
      (h_mark1 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u₁ = a₁.left ≫ y.of.obj.curve.marking i)
      (h_f1 : u₁ ≫ (y.of.obj.map ≫ Limits.pullback.fst _ _) = (z.of.obj.map ≫ Limits.pullback.fst _ _))
      (h_pb2 : CategoryTheory.IsPullback u₂ y.of.obj.curve.toBase x.of.obj.curve.toBase a₂.left)
      (h_mark2 : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u₂ = a₂.left ≫ x.of.obj.curve.marking i)
      (h_f2 : u₂ ≫ (x.of.obj.map ≫ Limits.pullback.fst _ _) = (y.of.obj.map ≫ Limits.pullback.fst _ _))
      (h_pb12 : CategoryTheory.IsPullback (u₁ ≫ u₂) z.of.obj.curve.toBase x.of.obj.curve.toBase (CommaMorphism.left (a₁ ≫ a₂)))
      (h_mark12 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ (u₁ ≫ u₂) = CommaMorphism.left (a₁ ≫ a₂) ≫ x.of.obj.curve.marking i)
      (h_f12 : (u₁ ≫ u₂) ≫ (x.of.obj.map ≫ Limits.pullback.fst _ _) = (z.of.obj.map ≫ Limits.pullback.fst _ _)) :
      pullbackIso (a₁ ≫ a₂) z x (u₁ ≫ u₂) h_pb12 h_mark12 h_f12 =
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackComp u₁ u₂).app (sheaf T x)).symm ≪≫
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback u₁).mapIso
            (pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2) ≪≫
          pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1
  pushforward_locallyFree_rank (S : Over B)
      (ξ : MarkedMapObject Y.hom S.hom n)
      (h_stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj)
      (h_deg :
        ∀ (K : Type u) [Field K] [IsAlgClosed K]
          (s : Spec (.of K) ⟶ S.left),
          let C_s := Limits.pullback ξ.of.obj.curve.toBase s
          let p_C : C_s ⟶ ξ.of.obj.curve.total := Limits.pullback.fst ξ.of.obj.curve.toBase s
          letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree K
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (p_C ≫ (ξ.of.obj.map ≫ Limits.pullback.fst _ _))).obj H) = (d : ℤ)) :
      ∃ (𝒰 : Scheme.OpenCover.{u} S.left),
        ∀ (i : 𝒰.I₀),
          Nonempty
            ((Scheme.Modules.pullback (𝒰.f i)).obj
              ((Scheme.Modules.pushforward ξ.of.obj.curve.toBase).obj (sheaf S ξ).obj) ≅
              SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))))


end

end Stack

end HodgeAtoms
