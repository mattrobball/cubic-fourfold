module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.relative_evaluation.realization.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

theorem seidelRealizationSection {Y X F : Scheme.{0}} (i : F ⟶ X) (g : X ⟶ Y)
    (j : F ⟶ Y) (ca : j = i ≫ g) (Ω : Y.Modules)
    (ha : schemeStackMap j = (schemeStackMap i).vcomp (schemeStackMap g))
    {A : DifferentialStackModules (schemeStack Y)} (ξ : A ≅ Z[Y].obj Ω) :
    let L := fun {T : Scheme.{0}} (f : T ⟶ Y) =>
      C[f].hom.app Ω ≫ U[f,T,Y].map ξ.inv
    L j ≫ (dmModulePullbackCongr D[Y] D[F] ha).hom.app A ≫
      (dmModulePullbackComp (schemeStackMap i) (schemeStackMap g) D[F] D[X] D[Y]).inv.app A =
    Z[F].map ((Scheme.Modules.pullbackCongr ca).hom.app Ω) ≫
      Z[F].map ((Scheme.Modules.pullbackComp i g).inv.app Ω) ≫
      C[i].hom.app (P[g].obj Ω) ≫ U[i,F,X].map (L g) := by
  intro L
  let W := Z[Y].obj Ω
  let B := dmModulePullbackComp (schemeStackMap i) (schemeStackMap g) D[F] D[X] D[Y]
  let K := dmModulePullbackCongr D[Y] D[F] ha
  have h := seidelRealizationComp i g j ca Ω ha
  have hn := K.hom.naturality ξ.inv
  have hm := B.inv.naturality ξ.inv
  simp only [Functor.comp_map] at hm
  dsimp only [L]
  rw [Category.assoc, ← Category.assoc (U[j,F,Y].map ξ.inv), hn, Category.assoc, hm,
    ← Category.assoc (K.hom.app _), ← Category.assoc, h]
  simp only [Category.assoc, Functor.map_comp]

theorem seidelRealizationSquare {Y X F V : Scheme.{0}}
    (x : F ⟶ X) (i : X ⟶ Y) (z : F ⟶ V) (c : V ⟶ Y) (h : x ≫ i = z ≫ c)
    (Ω : Y.Modules) {A : DifferentialStackModules (schemeStack Y)} (ξ : A ≅ Z[Y].obj Ω)
    (hx : schemeStackMap (x ≫ i) = (schemeStackMap x).vcomp (schemeStackMap i))
    (hz : schemeStackMap (x ≫ i) = (schemeStackMap z).vcomp (schemeStackMap c))
    {N : DifferentialStackModules (schemeStack F)}
    (a : U[x,F,X].obj (U[i,X,Y].obj A) ⟶ N)
    (b : U[z,F,V].obj (U[c,V,Y].obj A) ⟶ N)
    (he : (dmModulePullbackCongr D[Y] D[F] hx).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap x) (schemeStackMap i) D[F] D[X] D[Y]).inv.app A ≫ a =
      (dmModulePullbackCongr D[Y] D[F] hz).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap z) (schemeStackMap c) D[F] D[V] D[Y]).inv.app A ≫ b) :
    C[x].hom.app (P[i].obj Ω) ≫ U[x,F,X].map (C[i].hom.app Ω ≫ U[i,X,Y].map ξ.inv) ≫ a =
    Z[F].map ((Scheme.Modules.pullbackComp x i).hom.app Ω) ≫
      Z[F].map ((Scheme.Modules.pullbackCongr h).hom.app Ω) ≫
      Z[F].map ((Scheme.Modules.pullbackComp z c).inv.app Ω) ≫
      C[z].hom.app (P[c].obj Ω) ≫ U[z,F,V].map (C[c].hom.app Ω ≫ U[c,V,Y].map ξ.inv) ≫ b := by
  have h₁ := seidelRealizationSection x i _ rfl Ω hx ξ
  have h₂ := seidelRealizationSection z c _ h Ω hz ξ
  have hid : (Scheme.Modules.pullbackCongr (rfl : x ≫ i = x ≫ i)).hom.app Ω = 𝟙 _ := by rfl
  dsimp only at h₁ h₂
  rw [hid, Z[F].map_id, Category.id_comp] at h₁
  apply (cancel_epi (Z[F].map ((Scheme.Modules.pullbackComp x i).inv.app Ω))).mp
  rw [← Category.assoc _ (Z[F].map ((Scheme.Modules.pullbackComp x i).hom.app Ω)),
    ← Z[F].map_comp, Iso.inv_hom_id_app, Z[F].map_id, Category.id_comp]
  have h₃ := congrArg (fun t => t ≫ a) h₁.symm
  have h₄ := congrArg (fun t => t ≫ b) h₂
  simp only [Category.assoc] at h₃ h₄
  rw [h₃, he, h₄]
end HodgeAtoms
