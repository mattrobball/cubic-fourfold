module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- The induced coherent `G`-linearization on `Sym² E` obtained by applying the `Sym²` functor to
the linearization isomorphism of `E` and conjugating by the canonical pullback symmetric-power
comparison isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.sym2_linearization"]
noncomputable def sym2Linearization
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E) :
    CoherentLinearizationGeneral (G := G) p
      ((SheafOfModules.symmetricPower X.sheaf 2).obj E) :=
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
    fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
  let GX : Scheme := (Over.forget S).obj (G ⊗ Over.mk p)
  let a : GX ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
  let q : GX ⟶ X := (Over.forget S).map (snd G (Over.mk p))
  let Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E := L.pullbackIso
  let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
  let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
  @Classical.choose
    (CoherentLinearizationGeneral (G := G) p ((sym2 X).obj E))
    (fun L₂ ↦ L₂.pullbackIso = ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm)
    (private_decl% (sym2Linearization_exists p E L))

/-- The pullback isomorphism of the chosen linearization is the conjugate of
the symmetric square of the original linearization. -/
theorem sym2Linearization_pullbackIso
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme}
    [SheafOfModules.IsCoherent (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf X.sheaf))]
    (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E) :
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  let sym2 : ∀ (Y : Scheme), Y.Modules ⥤ Y.Modules :=
    fun Y ↦ _root_.SheafOfModules.symmetricPower Y.sheaf 2
  let GX : Scheme := (Over.forget S).obj (G ⊗ Over.mk p)
  let a : GX ⟶ X := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
  let q : GX ⟶ X := (Over.forget S).map (snd G (Over.mk p))
  let Liso : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback q).obj E := L.pullbackIso
  let ca : (Scheme.Modules.pullback a).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback a).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison a 2).app E)
  let cq : (Scheme.Modules.pullback q).obj ((sym2 X).obj E) ≅
      (sym2 GX).obj ((Scheme.Modules.pullback q).obj E) :=
    asIso ((Scheme.Modules.pullbackSymmetricPowerComparison q 2).app E)
  (sym2Linearization p E L).pullbackIso = ca ≪≫ (sym2 GX).mapIso Liso ≪≫ cq.symm := by
  exact Classical.choose_spec (sym2Linearization_exists p E L)

end HodgeAtoms

end
