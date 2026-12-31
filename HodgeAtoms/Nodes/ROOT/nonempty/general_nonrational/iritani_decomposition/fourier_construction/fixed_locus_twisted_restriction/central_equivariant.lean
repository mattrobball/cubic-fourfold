module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_sub

public section
open CategoryTheory AlgebraicGeometry
open scoped MonObj
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1


local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option cleanup.letToHave false
local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)

local notation "pr[" T "," M "," m "]" => groupSchemeActionProjectionPseudofunctor T ⟨M,m⟩

/-- For an equivariant absolute-to-relative arrow the translated trace
descends to the central quotient and its translation commutes with that arrow. -/
theorem bigJFixed_central_equivariant
    {S : Scheme.{0}} {T₀ : Over S} [GrpObj T₀]
    {X M Y Z W : StackInGroupoids.{0}}
    {toBase : StackInGroupoids.Hom M (schemeStack S)}
    (act : DmStackGroupAction (G := T₀) M toBase)
    {f : StackInGroupoids.Hom X M}
    {k k₂ : StackInGroupoids.Hom Y X}
    {i : StackInGroupoids.Hom Z Y}
    {j : StackInGroupoids.Hom W (groupSchemeActionProduct T₀ ⟨M,toBase⟩).X}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W M}
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,M;j.vcomp (pr[T₀,M,toBase]),gOuter])
    (curveCell₂ : Cell[Z,X;i.vcomp k₂,kOuter])
    (baseCell₂ : Cell[W,M;j.vcomp act.smul,gOuter])
    (hX : IsDeligneMumford X) (hM₀ : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford (groupSchemeActionProduct T₀ ⟨M,toBase⟩).X)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {A H : DerivedCategory (Mod[X])} {V : DerivedCategory (Mod[M])}
    (e : V ≅ (F[f,hM₀,hX]).obj (A ⊗ H))
    (α : (K[k,hX,hY]).obj A ⟶ (K[k₂,hX,hY]).obj A)
    {D : DerivedCategory (Mod[M])}
    {hTrip : IsDeligneMumford (tripDom (G := T₀) toBase)}
    (dD : EquivariantActionGroupoidDescent S T₀ hM₀ act D hT (smallEtaleHasDerivedCategory _)
      hTrip (smallEtaleHasDerivedCategory _))
    (dV : EquivariantActionGroupoidDescent S T₀ hM₀ act V hT (smallEtaleHasDerivedCategory _)
      hTrip (smallEtaleHasDerivedCategory _))
    (y : D ⟶ V) (hy : IsEquivariantDerivedHom hM₀ act dD dV y)
    (tr : IsTraceTranslation (X := X) (M := M) (Y := Y) (T := (groupSchemeActionProduct T₀ ⟨M,toBase⟩).X) (Z := Z) (W := W) (f := f) (r := r) (gOuter := gOuter) (kOuter := kOuter) (i := i) (j := j) (k := k) (k₂ := k₂) (g := (pr[T₀,M,toBase])) (g₂ := act.smul)
      outer curveCell baseCell curveCell₂ baseCell₂ hX hM₀ hY hT hZ hW (A := A) (H := H) e α dV.descentIso.hom) :
    let θ := dmEtaleDerivedTriangleComparison (X := (groupSchemeActionProduct T₀ ⟨M,toBase⟩).X) (pr[T₀,M,toBase]) j gOuter baseCell hT hM₀ hW
    let θ₂ := dmEtaleDerivedTriangleComparison act.smul j gOuter baseCell₂ hT hM₀ hW
    let ξ := dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ
    let ξ₂ := dmEtaleDerivedTriangleComparison k₂ i kOuter curveCell₂ hY hX hZ
    let L := K[kOuter,hX,hZ]
    let R := F[r,hW,hZ]
    let G := K[gOuter,hM₀,hW]
    let t : L.obj A ⟶ L.obj A := ξ.inv.app A ≫ (K[i,hY,hZ]).map α ≫ ξ₂.hom.app A
    let a := G.map y
    let d := (θ.inv.app D ≫ (dmStackDerivedPullback j hT hW).map dD.descentIso.hom ≫ θ₂.hom.app D) - 𝟙 _
    ∀ {B J N : DerivedCategory (Mod[Z])}
      (p : L.obj A ⟶ B) (s : B ⟶ L.obj A),
      s ≫ p = 𝟙 B → t ≫ p = p → s ≫ t = s → IsIso (t - 𝟙 _ + p ≫ s) →
    ∀ {O E : DerivedCategory (Mod[W])}
      (e₁ : G.obj V ≅ R.obj (L.obj A ⊗ N)) (e₂ : O ≅ R.obj (B ⊗ N))
      (l : L.obj H ⟶ J) (b : J ⟶ N),
      e₁.hom = G.map e.hom ≫ nodalCartesianDerivedComparison outer hX hM₀ hZ hW (A ⊗ H) ≫
        R.map (δ L A H ≫ (L.obj A ◁ l)) ≫ R.map (L.obj A ◁ b) →
    ∀ (φ : G.obj V ⟶ E) (ψ : O ⟶ E), φ = e₁.hom ≫ R.map (p ▷ N) ≫ e₂.inv ≫ ψ →
    ∃ (Q : Retract O (G.obj V)) (d' : G.obj V ⟶ G.obj V),
      Q.r = e₁.hom ≫ R.map (p ▷ N) ≫ e₂.inv ∧ φ = Q.r ≫ ψ ∧
      Q.i ≫ d' = 0 ∧ d' ≫ Q.r = 0 ∧ IsIso (d' + Q.r ≫ Q.i) ∧ d ≫ a = a ≫ d' := by
  intro θ θ₂ ξ ξ₂ L R G t a d B J N p s hs hp hi ht O E e₁ e₂ l b he φ ψ hφ
  have ha := bigJFixed_translate_sub hM₀ act dD dV y hy hW gOuter j baseCell baseCell₂
  obtain ⟨Q,hq,hφ₀,hi₀,hr₀,hd₀⟩ := bigJFixed_central_transport (X := X) (M := M) (Y := Y) (Z := Z) (W := W)
    (T := (groupSchemeActionProduct T₀ ⟨M,toBase⟩).X)
    (k := k) (k₂ := k₂) (g := pr[T₀,M,toBase]) (g₂ := act.smul)
    (f := f) (i := i) (j := j) (r := r) (kOuter := kOuter) (gOuter := gOuter)
    outer curveCell baseCell curveCell₂ baseCell₂ hX hM₀ hY hT hZ hW
    (A := A) (H := H) e α dV.descentIso.hom tr p s hs hp hi ht e₁ e₂ l b he φ ψ hφ
  exact ⟨Q,_,hq,hφ₀,hi₀,hr₀,hd₀,ha⟩
end HodgeAtoms.Stack
